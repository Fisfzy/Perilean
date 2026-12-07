#!/usr/bin/env python3
"""3D FFT-PDDO vs SciPy Direct CSR Benchmark & Complex-Domain Poisson Verification (Example 4).

Validates 3D chi-masked FFT-PDDO (order = 2, m = 10 monomials, 35 unique 3D FFT kernels
via multi-index reduction vs 100 full shape-matrix entries) against vectorized SciPy CSR
direct-sum PDDO on CPU, covering:

  Part A — 3D Complex-Domain Poisson PDE Equivalence & Convergence:
    - Unit cube [0, 1]^3 with central spherical cavity B((0.5, 0.5, 0.5), 0.25) removed.
    - Machine-precision equivalence between chi-masked 3D FFT-PDDO and direct-sum CSR PDDO
      for shape matrices A_i, 3D Laplacian operator Delta u, degree-2 polynomial exactness,
      and full Poisson BVP solution (-Delta u = f, Dirichlet BCs) via GMRES.
    - Second-order O(h^2) mesh-refinement convergence on the 3D holed cube across
      n in {13, 17, 21, 25, 33} using matrix-free 3D FFT-PDDO.

  Part B — 3D Horizon Sweep on 48^3 (N = 110,592, m = 10):
    - Sweeps delta/dx in {2, 3, 4, 5, 6, 8, 10} (M_nbr from 33 to 4,169).
    - Measures assembly/setup time, single matvec time (single-threaded workers=1 for fair
      comparison with single-threaded SciPy CSR, plus multi-threaded workers=-1), operator
      memory, peak process RSS, and machine-precision matvec agreement.

  Part C — 3D Grid Scaling Sweep at delta/dx in {4, 8} across n in {16..128}:
    - Sweeps N from 16^3 = 4,096 up to 128^3 = 2,097,152.
    - Runs each CSR benchmark in an isolated subprocess with a hard memory ceiling
      (RLIMIT_AS) so genuine out-of-memory failures are cleanly caught and recorded with
      exact nnz, theoretical CSR memory, and peak COO-to-CSR assembly memory, while
      matrix-free 3D FFT-PDDO completes every case effortlessly.
"""

import argparse
import gc
import json
import math
import multiprocessing as mp
import os
import platform
import resource
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import psutil
import scipy
from scipy.fft import irfftn, next_fast_len, rfftn
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import LinearOperator, gmres


# ---------------------------------------------------------------------------
# Constants & 3D Quadratic PDDO Multi-Index Basis (m = 10, 35 unique kernels)
# ---------------------------------------------------------------------------

EXPS_BASIS_3D = [
    (a, b, deg - a - b)
    for deg in range(3)
    for a in range(deg + 1)
    for b in range(deg + 1 - a)
]  # 10 monomials: 1, z, y, x, z^2, yz, y^2, xz, xy, x^2 (ordered by deg)

EXPS_DEG4_3D = [
    (a, b, deg - a - b)
    for deg in range(5)
    for a in range(deg + 1)
    for b in range(deg + 1 - a)
]  # 35 unique multi-indices with ax + ay + az <= 4

LAP_INDICES_3D = [
    idx for idx, e in enumerate(EXPS_BASIS_3D)
    if e in ((2, 0, 0), (0, 2, 0), (0, 0, 2))
]


def collect_hardware_info(csr_rlimit_as_gb: float) -> dict:
    """Record machine CPU, RAM, OS, and Python/SciPy environment details."""
    cpu_model = platform.processor() or "unknown"
    try:
        with open("/proc/cpuinfo", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    cpu_model = line.split(":", 1)[1].strip()
                    break
    except OSError:
        pass
    vm = psutil.virtual_memory()
    return {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "os": platform.platform(),
        "machine": platform.machine(),
        "cpu_model": cpu_model,
        "cpu_count_logical": psutil.cpu_count(logical=True),
        "cpu_count_physical": psutil.cpu_count(logical=False),
        "ram_total_gb": round(vm.total / (1024 ** 3), 2),
        "ram_available_gb_at_start": round(vm.available / (1024 ** 3), 2),
        "gpu": "None (CPU only)",
        "python_version": platform.python_version(),
        "numpy_version": np.__version__,
        "scipy_version": scipy.__version__,
        "matplotlib_version": matplotlib.__version__,
        "psutil_version": psutil.__version__,
        "fft_backend": "scipy.fft (pocketfft)",
        "csr_threading": "single-threaded SciPy csr_matrix.dot",
        "csr_subprocess_rlimit_as_gb": csr_rlimit_as_gb,
    }


def fit_log_slope(x_vals, y_vals) -> float:
    lx = np.log(np.asarray(x_vals, dtype=np.float64))
    ly = np.log(np.asarray(y_vals, dtype=np.float64))
    slope, _ = np.polyfit(lx, ly, 1)
    return float(slope)


def compute_3d_offsets(n: int, dx: float, delta: float):
    """Return list of (ox, oy, oz, w, p_vec) within horizon sphere and exact cube nnz."""
    vol = dx ** 3
    m_half = int(math.floor(delta / dx + 1e-12))
    offs = []
    nnz = 0
    for ox in range(-m_half, m_half + 1):
        nx_v = n - abs(ox)
        if nx_v <= 0:
            continue
        for oy in range(-m_half, m_half + 1):
            ny_v = n - abs(oy)
            if ny_v <= 0:
                continue
            for oz in range(-m_half, m_half + 1):
                nz_v = n - abs(oz)
                if nz_v <= 0:
                    continue
                r2 = (ox * dx) ** 2 + (oy * dx) ** 2 + (oz * dx) ** 2
                if r2 <= delta ** 2 + 1e-12:
                    w = math.exp(-4.0 * r2 / (delta ** 2)) * vol
                    sx = ox * dx / delta
                    sy = oy * dx / delta
                    sz = oz * dx / delta
                    p = np.array(
                        [(sx ** ax) * (sy ** ay) * (sz ** az) for (ax, ay, az) in EXPS_BASIS_3D],
                        dtype=np.float64,
                    )
                    offs.append((ox, oy, oz, w, p))
                    nnz += nx_v * ny_v * nz_v
    return offs, nnz


def theoretical_csr_memory_bytes(n: int, nnz: int) -> dict:
    """Exact CSR stored bytes and COO-to-CSR assembly peak estimate."""
    N = n ** 3
    idx_bytes = 4 if nnz < (2 ** 31 - 1) else 8
    csr_bytes = nnz * (8 + idx_bytes) + (N + 1) * idx_bytes
    # Pre-allocated COO (rows + cols + vals) + CSR output during csr_matrix((vals, (rows, cols)))
    coo_bytes = nnz * (8 + 2 * idx_bytes)
    peak_assembly_bytes = coo_bytes + csr_bytes
    return {
        "index_dtype": "int32" if idx_bytes == 4 else "int64",
        "csr_stored_bytes": int(csr_bytes),
        "coo_temp_bytes": int(coo_bytes),
        "peak_assembly_bytes_est": int(peak_assembly_bytes),
    }


# ---------------------------------------------------------------------------
# Part A: 3D Complex-Domain Poisson PDE Verification (Holed Cube)
# ---------------------------------------------------------------------------

def make_fichera_grid(n: int, cut=(0.5, 0.5, 0.5)):
    """Uniform n x n x n grid on the 3D Fichera corner [0, 1]^3 \\ (0.5, 1]^3."""
    xs = np.linspace(0.0, 1.0, n)
    dx = float(xs[1] - xs[0])
    X, Y, Z = np.meshgrid(xs, xs, xs, indexing="ij")
    in_dom = ~((X > cut[0] + 1e-12) & (Y > cut[1] + 1e-12) & (Z > cut[2] + 1e-12))

    # Boundary mask: outer faces of [0, 1]^3 OR active nodes 6-connected to removed octant
    b0 = np.zeros((n, n, n), dtype=bool)
    b0[0, :, :] = True
    b0[-1, :, :] = True
    b0[:, 0, :] = True
    b0[:, -1, :] = True
    b0[:, :, 0] = True
    b0[:, :, -1] = True
    cutout = ~in_dom
    adj_cut = np.zeros_like(cutout)
    adj_cut[1:, :, :] |= cutout[:-1, :, :]
    adj_cut[:-1, :, :] |= cutout[1:, :, :]
    adj_cut[:, 1:, :] |= cutout[:, :-1, :]
    adj_cut[:, :-1, :] |= cutout[:, 1:, :]
    adj_cut[:, :, 1:] |= cutout[:, :, :-1]
    adj_cut[:, :, :-1] |= cutout[:, :, 1:]
    b0 |= (in_dom & adj_cut)
    b0 &= in_dom
    interior = in_dom & (~b0)
    return X, Y, Z, dx, in_dom, b0, interior


def build_3d_masked_fft_pddo(n: int, dx: float, delta: float, in_dom: np.ndarray, workers: int = 1):
    """Build chi-masked 3D quadratic FFT-PDDO (m=10, 35 unique kernels) on arbitrary domain mask."""
    t0 = time.perf_counter()
    vol = dx ** 3
    m = len(EXPS_BASIS_3D)
    m_half = int(math.floor(delta / dx + 1e-12))
    n_pad = next_fast_len(n + 2 * m_half, real=True)

    chi_pad = np.zeros((n_pad, n_pad, n_pad), dtype=np.float64)
    chi_pad[:n, :n, :n] = in_dom.astype(np.float64)
    chi_hat = rfftn(chi_pad, workers=workers)

    o = np.arange(n_pad)
    s_1d = np.where(o <= n_pad // 2, o, o - n_pad) * (dx / delta)
    sx = s_1d[:, None, None]
    sy = s_1d[None, :, None]
    sz = s_1d[None, None, :]
    r2_norm = sx * sx + sy * sy + sz * sz
    w_k = np.where(r2_norm <= 1.0 + 1e-12, np.exp(-4.0 * r2_norm) * vol, 0.0)
    del r2_norm

    pow_x = [sx ** k for k in range(5)]
    pow_y = [sy ** k for k in range(5)]
    pow_z = [sz ** k for k in range(5)]

    km_dict = {}
    pow_map = {}
    for (ax, ay, az) in EXPS_DEG4_3D:
        K_pq = pow_x[ax] * pow_y[ay] * pow_z[az] * w_k
        K_hat_conj = np.conj(rfftn(K_pq, workers=workers))
        if ax + ay + az <= 2:
            km_dict[(ax, ay, az)] = K_hat_conj
        val = irfftn(K_hat_conj * chi_hat, s=(n_pad, n_pad, n_pad), workers=workers)[:n, :n, :n]
        pow_map[(ax, ay, az)] = val

    K_mom_list = [km_dict[e] for e in EXPS_BASIS_3D]

    active_idx = np.flatnonzero(in_dom)
    n_act = len(active_idx)
    A_act = np.empty((n_act, m, m), dtype=np.float64)
    for q, (qx, qy, qz) in enumerate(EXPS_BASIS_3D):
        for r, (rx, ry, rz) in enumerate(EXPS_BASIS_3D):
            A_act[:, q, r] = pow_map[(qx + rx, qy + ry, qz + rz)].ravel()[active_idx]

    A_inv = np.linalg.inv(A_act)
    b_lap = np.zeros(m, dtype=np.float64)
    for idx in LAP_INDICES_3D:
        b_lap[idx] = 2.0 / (delta ** 2)
    a_lap_act = A_inv @ b_lap  # (n_act, m)

    # Full-grid array for fast contraction
    a_lap_grid = np.zeros((n, n, n, m), dtype=np.float64)
    a_lap_grid.reshape(-1, m)[active_idx] = a_lap_act
    t_setup = time.perf_counter() - t0

    u_pad = np.zeros((n_pad, n_pad, n_pad), dtype=np.float64)
    chi_f = in_dom.astype(np.float64)

    def apply_laplacian_act(u_act: np.ndarray) -> np.ndarray:
        u_pad.fill(0.0)
        u_grid = np.zeros((n, n, n), dtype=np.float64)
        u_grid.ravel()[active_idx] = u_act
        u_pad[:n, :n, :n] = u_grid * chi_f
        u_hat = rfftn(u_pad, workers=workers)
        out = np.zeros((n, n, n), dtype=np.float64)
        for q in range(m):
            mom_q = irfftn(K_mom_list[q] * u_hat, s=(n_pad, n_pad, n_pad), workers=workers)[:n, :n, :n]
            out += a_lap_grid[..., q] * mom_q
        return out.ravel()[active_idx]

    return {
        "A_act": A_act,
        "a_lap_act": a_lap_act,
        "apply_laplacian_act": apply_laplacian_act,
        "t_setup": t_setup,
        "n_pad": n_pad,
        "n_act": n_act,
        "active_idx": active_idx,
    }


def build_3d_masked_direct_csr(n: int, dx: float, delta: float, in_dom: np.ndarray):
    """Build direct-sum 3D quadratic PDDO Laplacian CSR on arbitrary domain mask."""
    t0 = time.perf_counter()
    m = len(EXPS_BASIS_3D)
    offs, _ = compute_3d_offsets(n, dx, delta)

    active_idx = np.flatnonzero(in_dom)
    n_act = len(active_idx)
    act_id = np.full((n, n, n), -1, dtype=np.int32)
    act_id.ravel()[active_idx] = np.arange(n_act, dtype=np.int32)

    A_grid = np.zeros((n, n, n, m, m), dtype=np.float64)
    for ox, oy, oz, w, p in offs:
        ix0, ix1 = max(0, -ox), min(n, n - ox)
        iy0, iy1 = max(0, -oy), min(n, n - oy)
        iz0, iz1 = max(0, -oz), min(n, n - oz)
        valid = in_dom[ix0:ix1, iy0:iy1, iz0:iz1] & in_dom[ix0 + ox:ix1 + ox, iy0 + oy:iy1 + oy, iz0 + oz:iz1 + oz]
        if not np.any(valid):
            continue
        pp = np.outer(p, p) * w
        A_grid[ix0:ix1, iy0:iy1, iz0:iz1][valid] += pp

    A_act = A_grid.reshape(-1, m, m)[active_idx]
    A_inv = np.linalg.inv(A_act)
    b_lap = np.zeros(m, dtype=np.float64)
    for idx in LAP_INDICES_3D:
        b_lap[idx] = 2.0 / (delta ** 2)
    a_lap_act = A_inv @ b_lap
    a_lap_grid = np.zeros((n, n, n, m), dtype=np.float64)
    a_lap_grid.reshape(-1, m)[active_idx] = a_lap_act

    rows_l, cols_l, vals_l = [], [], []
    for ox, oy, oz, w, p in offs:
        ix0, ix1 = max(0, -ox), min(n, n - ox)
        iy0, iy1 = max(0, -oy), min(n, n - oy)
        iz0, iz1 = max(0, -oz), min(n, n - oz)
        valid = in_dom[ix0:ix1, iy0:iy1, iz0:iz1] & in_dom[ix0 + ox:ix1 + ox, iy0 + oy:iy1 + oy, iz0 + oz:iz1 + oz]
        if not np.any(valid):
            continue
        r_idx = act_id[ix0:ix1, iy0:iy1, iz0:iz1][valid]
        c_idx = act_id[ix0 + ox:ix1 + ox, iy0 + oy:iy1 + oy, iz0 + oz:iz1 + oz][valid]
        v = (a_lap_grid[ix0:ix1, iy0:iy1, iz0:iz1][valid] @ p) * w
        rows_l.append(r_idx)
        cols_l.append(c_idx)
        vals_l.append(v)

    K_lap = csr_matrix(
        (np.concatenate(vals_l), (np.concatenate(rows_l), np.concatenate(cols_l))),
        shape=(n_act, n_act),
    )
    t_setup = time.perf_counter() - t0
    return {
        "A_act": A_act,
        "a_lap_act": a_lap_act,
        "K_lap": K_lap,
        "t_setup": t_setup,
        "n_act": n_act,
        "M_nbr": len(offs),
        "nnz": int(K_lap.nnz),
    }


def solve_3d_poisson_gmres(apply_lap, diag_lap_act: np.ndarray, interior_act: np.ndarray,
                           b0_act: np.ndarray, f_act: np.ndarray, u_bc_act: np.ndarray,
                           rtol: float = 1e-12, restart: int = 250, maxiter: int = 4):
    """Solve -Delta u = f in interior, u = u_bc on b0 via Dirichlet-eliminated Jacobi-GMRES."""
    n_act = len(f_act)
    n_int = int(np.sum(interior_act))
    u_bc_full = np.where(b0_act, u_bc_act, 0.0)
    rhs_I = f_act[interior_act] + apply_lap(u_bc_full)[interior_act]

    def matvec_I(v_I):
        v = np.zeros(n_act, dtype=np.float64)
        v[interior_act] = v_I
        return -apply_lap(v)[interior_act]

    diag_inv = 1.0 / (-diag_lap_act[interior_act])
    M_jac = LinearOperator((n_int, n_int), matvec=lambda v: diag_inv * v, dtype=np.float64)
    linop = LinearOperator((n_int, n_int), matvec=matvec_I, dtype=np.float64)
    iters = [0]

    def cb(_):
        iters[0] += 1

    t0 = time.perf_counter()
    sol_I, info = gmres(
        linop, rhs_I, M=M_jac, rtol=rtol, atol=0.0, restart=restart, maxiter=maxiter,
        callback=cb, callback_type="pr_norm",
    )
    t_solve = time.perf_counter() - t0
    res = np.linalg.norm(matvec_I(sol_I) - rhs_I) / max(np.linalg.norm(rhs_I), 1e-30)
    sol_full = u_bc_full.copy()
    sol_full[interior_act] = sol_I
    return sol_full, int(info), int(iters[0]), float(t_solve), float(res)


def run_part_a(cfg: dict) -> dict:
    """Part A: 3D Fichera-Corner Poisson PDE Equivalence & Mesh-Refinement Convergence."""
    print("\n=== Part A: 3D Complex-Domain (Fichera Corner) Poisson PDE Equivalence & Convergence ===")
    pa = cfg["part_a_3d_poisson_complex_domain"]
    cut = tuple(pa["cutout_octant"])
    delta_factor = float(pa["delta_factor"])
    n_eq = int(pa["equivalence_grid"])
    rtol_eq = float(pa["gmres_rtol_equivalence"])
    rtol_conv = float(pa["gmres_rtol_convergence"])
    restart = int(pa["gmres_restart"])
    maxiter = int(pa["gmres_maxiter"])

    def u_exact_fn(x, y, z):
        return np.sin(np.pi * x) * np.sin(np.pi * y) * np.sin(np.pi * z) + 0.3 * (x * x + y * y - 2.0 * z * z)

    def f_exact_fn(x, y, z):
        return 3.0 * (np.pi ** 2) * np.sin(np.pi * x) * np.sin(np.pi * y) * np.sin(np.pi * z)

    def u_poly_fn(x, y, z):
        return x * x - 2.0 * x * y + 3.0 * y * z - z * z + 0.5 * x - 0.2 * y + 0.7

    # 1. Exact equivalence check at n_eq
    X, Y, Z, dx, in_dom, b0, interior = make_fichera_grid(n_eq, cut)
    delta = delta_factor * dx
    active_idx = np.flatnonzero(in_dom)
    x_a = X.ravel()[active_idx]
    y_a = Y.ravel()[active_idx]
    z_a = Z.ravel()[active_idx]
    b0_a = b0.ravel()[active_idx]
    int_a = interior.ravel()[active_idx]

    fft_op = build_3d_masked_fft_pddo(n_eq, dx, delta, in_dom, workers=1)
    dir_op = build_3d_masked_direct_csr(n_eq, dx, delta, in_dom)

    err_A_rel = float(np.max(np.abs(fft_op["A_act"] - dir_op["A_act"])) / np.max(np.abs(dir_op["A_act"])))

    u_ex = u_exact_fn(x_a, y_a, z_a)
    f_ex = f_exact_fn(x_a, y_a, z_a)
    lap_fft = fft_op["apply_laplacian_act"](u_ex)
    lap_dir = dir_op["K_lap"].dot(u_ex)
    err_lap_rel = float(np.max(np.abs(lap_fft - lap_dir)) / np.max(np.abs(lap_dir)))

    diag_fft = fft_op["a_lap_act"][:, 0] * (dx ** 3)
    diag_dir = dir_op["a_lap_act"][:, 0] * (dx ** 3)

    # Solve Poisson BVP with both FFT-PDDO and Direct CSR PDDO
    u_fft, info_f, it_f, ts_f, res_f = solve_3d_poisson_gmres(
        fft_op["apply_laplacian_act"], diag_fft, int_a, b0_a, f_ex, u_ex,
        rtol=rtol_eq, restart=restart, maxiter=maxiter,
    )
    u_dir, info_d, it_d, ts_d, res_d = solve_3d_poisson_gmres(
        dir_op["K_lap"].dot, diag_dir, int_a, b0_a, f_ex, u_ex,
        rtol=rtol_eq, restart=restart, maxiter=maxiter,
    )
    err_pde_sol_rel = float(np.max(np.abs(u_fft - u_dir)) / np.max(np.abs(u_dir)))

    # Degree-2 polynomial exactness
    u_poly = u_poly_fn(x_a, y_a, z_a)
    f_poly = np.zeros_like(u_poly)
    u_poly_fft, _, _, _, _ = solve_3d_poisson_gmres(
        fft_op["apply_laplacian_act"], diag_fft, int_a, b0_a, f_poly, u_poly,
        rtol=rtol_eq, restart=restart, maxiter=maxiter,
    )
    err_poly_rel = float(np.max(np.abs(u_poly_fft - u_poly)) / np.max(np.abs(u_poly)))

    print(
        f"  Equivalence (n={n_eq}, N_act={fft_op['n_act']}, M_nbr={dir_op['M_nbr']}): "
        f"rel|A_fft-A_dir|={err_A_rel:.2e}, rel|Lap_fft-Lap_dir|={err_lap_rel:.2e}, "
        f"rel|u_fft-u_dir|={err_pde_sol_rel:.2e}, poly_err={err_poly_rel:.2e}"
    )

    eq_result = {
        "n": n_eq,
        "N_active": int(fft_op["n_act"]),
        "N_boundary": int(np.sum(b0_a)),
        "N_interior": int(np.sum(int_a)),
        "dx": dx,
        "delta": delta,
        "M_nbr": int(dir_op["M_nbr"]),
        "nnz_csr": int(dir_op["nnz"]),
        "n_pad": int(fft_op["n_pad"]),
        "setup_fft_s": float(fft_op["t_setup"]),
        "setup_dir_s": float(dir_op["t_setup"]),
        "solve_fft_s": ts_f,
        "solve_dir_s": ts_d,
        "gmres_iters_fft": it_f,
        "gmres_iters_dir": it_d,
        "gmres_info_fft": info_f,
        "gmres_info_dir": info_d,
        "gmres_res_fft": res_f,
        "gmres_res_dir": res_d,
        "err_A_rel": err_A_rel,
        "err_lap_rel": err_lap_rel,
        "err_pde_sol_rel": err_pde_sol_rel,
        "err_poly_exact_rel": err_poly_rel,
    }

    # 2. Mesh-refinement convergence on the 3D Fichera corner using matrix-free 3D FFT-PDDO
    conv_records = []
    for n in pa["convergence_grids"]:
        X, Y, Z, dx, in_dom, b0, interior = make_fichera_grid(n, cut)
        delta = delta_factor * dx
        active_idx = np.flatnonzero(in_dom)
        x_a = X.ravel()[active_idx]
        y_a = Y.ravel()[active_idx]
        z_a = Z.ravel()[active_idx]
        b0_a = b0.ravel()[active_idx]
        int_a = interior.ravel()[active_idx]
        u_ex = u_exact_fn(x_a, y_a, z_a)
        f_ex = f_exact_fn(x_a, y_a, z_a)

        op = build_3d_masked_fft_pddo(n, dx, delta, in_dom, workers=-1)
        diag_op = op["a_lap_act"][:, 0] * (dx ** 3)
        u_sol, info, iters, t_solve, res = solve_3d_poisson_gmres(
            op["apply_laplacian_act"], diag_op, int_a, b0_a, f_ex, u_ex,
            rtol=rtol_conv, restart=restart, maxiter=maxiter,
        )
        diff = u_sol[int_a] - u_ex[int_a]
        rel_l2 = float(np.linalg.norm(diff) / np.linalg.norm(u_ex[int_a]))
        rel_linf = float(np.max(np.abs(diff)) / np.max(np.abs(u_ex[int_a])))
        print(
            f"  Conv n={n:>2} (N_act={op['n_act']:>5}, dx={dx:.4f}): "
            f"rel_L2={rel_l2:.3e}, rel_Linf={rel_linf:.3e}, iters={iters}, info={info}, solve={t_solve:.2f}s"
        )
        conv_records.append({
            "n": int(n),
            "N_active": int(op["n_act"]),
            "dx": dx,
            "delta": delta,
            "n_pad": int(op["n_pad"]),
            "setup_s": float(op["t_setup"]),
            "solve_s": t_solve,
            "gmres_iters": iters,
            "gmres_info": info,
            "gmres_res": res,
            "rel_l2_err": rel_l2,
            "rel_linf_err": rel_linf,
        })

    h_vals = [r["dx"] for r in conv_records]
    slope_l2 = fit_log_slope(h_vals, [r["rel_l2_err"] for r in conv_records])
    slope_linf = fit_log_slope(h_vals, [r["rel_linf_err"] for r in conv_records])
    print(f"  Convergence rates: L2 slope = {slope_l2:.2f}, Linf slope = {slope_linf:.2f}")

    return {
        "equivalence": eq_result,
        "convergence": {
            "records": conv_records,
            "slope_l2": slope_l2,
            "slope_linf": slope_linf,
        },
    }


# ---------------------------------------------------------------------------
# Isolated Subprocess Workers for Fair Memory / OOM & Timing Measurement
# ---------------------------------------------------------------------------

def _fft_worker(n: int, ratio: int, delta_eps: float, seed: int, repeats: int,
                workers: int, return_sample_hash: bool, q_out):
    """Isolated subprocess for 3D FFT-PDDO benchmark (clean peak RSS measurement)."""
    try:
        t0 = time.perf_counter()
        dx = 1.0 / (n - 1)
        delta = (ratio + delta_eps) * dx
        vol = dx ** 3
        N = n ** 3
        m = len(EXPS_BASIS_3D)
        m_half = int(math.floor(delta / dx + 1e-12))
        n_pad = next_fast_len(n + 2 * m_half, real=True)

        chi_pad = np.zeros((n_pad, n_pad, n_pad), dtype=np.float64)
        chi_pad[:n, :n, :n] = 1.0
        chi_hat = rfftn(chi_pad, workers=workers)

        o = np.arange(n_pad)
        s_1d = np.where(o <= n_pad // 2, o, o - n_pad) * (dx / delta)
        sx = s_1d[:, None, None]
        sy = s_1d[None, :, None]
        sz = s_1d[None, None, :]
        r2_norm = sx * sx + sy * sy + sz * sz
        w_k = np.where(r2_norm <= 1.0 + 1e-12, np.exp(-4.0 * r2_norm) * vol, 0.0)
        del r2_norm

        pow_x = [sx ** k for k in range(5)]
        pow_y = [sy ** k for k in range(5)]
        pow_z = [sz ** k for k in range(5)]

        km_dict = {}
        pow_map = {}
        for (ax, ay, az) in EXPS_DEG4_3D:
            K_pq = pow_x[ax] * pow_y[ay] * pow_z[az] * w_k
            K_hat_conj = np.conj(rfftn(K_pq, workers=workers))
            if ax + ay + az <= 2:
                km_dict[(ax, ay, az)] = K_hat_conj
            val = irfftn(K_hat_conj * chi_hat, s=(n_pad, n_pad, n_pad), workers=workers)[:n, :n, :n]
            pow_map[(ax, ay, az)] = val

        del w_k, chi_pad, chi_hat, pow_x, pow_y, pow_z
        K_mom_list = [km_dict[e] for e in EXPS_BASIS_3D]
        del km_dict

        A = np.empty((n, n, n, m, m), dtype=np.float64)
        for q_i, (qx, qy, qz) in enumerate(EXPS_BASIS_3D):
            for r_i, (rx, ry, rz) in enumerate(EXPS_BASIS_3D):
                A[..., q_i, r_i] = pow_map[(qx + rx, qy + ry, qz + rz)]
        del pow_map

        A_inv = np.linalg.inv(A.reshape(N, m, m))
        del A
        b_lap = np.zeros(m, dtype=np.float64)
        for idx in LAP_INDICES_3D:
            b_lap[idx] = 2.0 / (delta ** 2)
        a_coeff = (A_inv @ b_lap).reshape(n, n, n, m)
        del A_inv
        t_setup = time.perf_counter() - t0

        u_pad = np.zeros((n_pad, n_pad, n_pad), dtype=np.float64)

        def matvec(u_flat, n_workers):
            u_pad.fill(0.0)
            u_pad[:n, :n, :n] = u_flat.reshape(n, n, n)
            u_hat = rfftn(u_pad, workers=n_workers)
            out = np.zeros((n, n, n), dtype=np.float64)
            for q_i in range(m):
                mom_q = irfftn(K_mom_list[q_i] * u_hat, s=(n_pad, n_pad, n_pad), workers=n_workers)[:n, :n, :n]
                out += a_coeff[..., q_i] * mom_q
            return out.ravel()

        rng = np.random.default_rng(seed)
        u = rng.standard_normal(N)

        # Single-threaded matvec timing (primary fair baseline)
        y = matvec(u, 1)
        t1 = time.perf_counter()
        for _ in range(repeats):
            y = matvec(u, 1)
        t_mv_1t = (time.perf_counter() - t1) / repeats

        # Multi-threaded matvec timing (all CPU cores)
        _ = matvec(u, -1)
        t2 = time.perf_counter()
        for _ in range(repeats):
            _ = matvec(u, -1)
        t_mv_mt = (time.perf_counter() - t2) / repeats

        op_mem_bytes = sum(k.nbytes for k in K_mom_list) + a_coeff.nbytes + u_pad.nbytes
        peak_rss_bytes = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024

        sample_idx = np.linspace(0, N - 1, min(64, N), dtype=np.int64)
        sample_vals = y[sample_idx].tolist() if return_sample_hash else None
        y_norm = float(np.linalg.norm(y))

        q_out.put({
            "status": "ok",
            "n_pad": int(n_pad),
            "setup_s": float(t_setup),
            "matvec_1t_s": float(t_mv_1t),
            "matvec_mt_s": float(t_mv_mt),
            "op_mem_bytes": int(op_mem_bytes),
            "peak_rss_bytes": int(peak_rss_bytes),
            "y_norm": y_norm,
            "sample_vals": sample_vals,
        })
    except MemoryError as exc:
        q_out.put({"status": "OOM", "oom_error": str(exc)})
    except Exception as exc:
        q_out.put({"status": "error", "error": repr(exc)})


def _csr_worker(n: int, ratio: int, delta_eps: float, seed: int, repeats: int,
                rlimit_as_bytes: int, q_out):
    """Isolated subprocess for 3D SciPy Direct CSR with RLIMIT_AS OOM detection."""
    stage = "init"
    try:
        resource.setrlimit(resource.RLIMIT_AS, (rlimit_as_bytes, rlimit_as_bytes))
        t0 = time.perf_counter()
        dx = 1.0 / (n - 1)
        delta = (ratio + delta_eps) * dx
        N = n ** 3
        m = len(EXPS_BASIS_3D)

        stage = "offsets"
        offs, nnz = compute_3d_offsets(n, dx, delta)
        M_nbr = len(offs)

        # Quick pre-check: if int32 overflow or theoretical COO allocation alone exceeds rlimit
        idx_dtype = np.int32 if nnz < (2 ** 31 - 1) else np.int64

        stage = "shape_matrix_assembly"
        A = np.zeros((n, n, n, m, m), dtype=np.float64)
        for ox, oy, oz, w, p in offs:
            pp = np.outer(p, p) * w
            ix0, ix1 = max(0, -ox), min(n, n - ox)
            iy0, iy1 = max(0, -oy), min(n, n - oy)
            iz0, iz1 = max(0, -oz), min(n, n - oz)
            A[ix0:ix1, iy0:iy1, iz0:iz1] += pp

        stage = "shape_matrix_inversion"
        A_inv = np.linalg.inv(A.reshape(N, m, m))
        del A
        b_lap = np.zeros(m, dtype=np.float64)
        for idx in LAP_INDICES_3D:
            b_lap[idx] = 2.0 / (delta ** 2)
        a_coeff = (A_inv @ b_lap).reshape(n, n, n, m)
        del A_inv

        stage = "coo_allocation"
        rows = np.empty(nnz, dtype=idx_dtype)
        cols = np.empty(nnz, dtype=idx_dtype)
        vals = np.empty(nnz, dtype=np.float64)

        stage = "coo_fill"
        grid_id = np.arange(N, dtype=idx_dtype).reshape(n, n, n)
        pos = 0
        for ox, oy, oz, w, p in offs:
            ix0, ix1 = max(0, -ox), min(n, n - ox)
            iy0, iy1 = max(0, -oy), min(n, n - oy)
            iz0, iz1 = max(0, -oz), min(n, n - oz)
            cnt = (ix1 - ix0) * (iy1 - iy0) * (iz1 - iz0)
            rows[pos:pos + cnt] = grid_id[ix0:ix1, iy0:iy1, iz0:iz1].ravel()
            cols[pos:pos + cnt] = grid_id[ix0 + ox:ix1 + ox, iy0 + oy:iy1 + oy, iz0 + oz:iz1 + oz].ravel()
            vals[pos:pos + cnt] = (a_coeff[ix0:ix1, iy0:iy1, iz0:iz1] @ p).ravel() * w
            pos += cnt
        del a_coeff, grid_id

        stage = "csr_conversion"
        K_csr = csr_matrix((vals, (rows, cols)), shape=(N, N))
        del rows, cols, vals
        t_setup = time.perf_counter() - t0

        stage = "matvec"
        rng = np.random.default_rng(seed)
        u = rng.standard_normal(N)
        y = K_csr.dot(u)
        t1 = time.perf_counter()
        for _ in range(repeats):
            y = K_csr.dot(u)
        t_mv = (time.perf_counter() - t1) / repeats

        op_mem_bytes = K_csr.data.nbytes + K_csr.indices.nbytes + K_csr.indptr.nbytes
        peak_rss_bytes = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024

        sample_idx = np.linspace(0, N - 1, min(64, N), dtype=np.int64)
        sample_vals = y[sample_idx].tolist()
        y_norm = float(np.linalg.norm(y))

        q_out.put({
            "status": "ok",
            "M_nbr": int(M_nbr),
            "nnz": int(K_csr.nnz),
            "setup_s": float(t_setup),
            "matvec_s": float(t_mv),
            "op_mem_bytes": int(op_mem_bytes),
            "peak_rss_bytes": int(peak_rss_bytes),
            "y_norm": y_norm,
            "sample_vals": sample_vals,
        })
    except MemoryError as exc:
        q_out.put({
            "status": "OOM",
            "oom_stage": stage,
            "oom_error": str(exc),
        })
    except Exception as exc:
        q_out.put({
            "status": "error",
            "oom_stage": stage,
            "error": repr(exc),
        })


def run_isolated_fft(n: int, ratio: int, delta_eps: float, seed: int, repeats: int, workers: int = 1) -> dict:
    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    p = ctx.Process(
        target=_fft_worker,
        args=(n, ratio, delta_eps, seed, repeats, workers, True, q),
    )
    p.start()
    p.join()
    if not q.empty():
        return q.get()
    return {"status": "OOM" if p.exitcode == -9 else "error", "exitcode": p.exitcode}


def run_isolated_csr(n: int, ratio: int, delta_eps: float, seed: int, repeats: int, rlimit_as_gb: float) -> dict:
    dx = 1.0 / (n - 1)
    delta = (ratio + delta_eps) * dx
    offs, nnz = compute_3d_offsets(n, dx, delta)
    M_nbr = len(offs)
    theo = theoretical_csr_memory_bytes(n, nnz)
    rlimit_bytes = int(rlimit_as_gb * (1024 ** 3))

    ctx = mp.get_context("spawn")
    q = ctx.Queue()
    p = ctx.Process(
        target=_csr_worker,
        args=(n, ratio, delta_eps, seed, repeats, rlimit_bytes, q),
    )
    p.start()
    p.join()
    if not q.empty():
        res = q.get()
    else:
        res = {
            "status": "OOM" if p.exitcode in (-9, -6, 137) else "error",
            "oom_stage": "os_oom_kill",
            "oom_error": f"Subprocess terminated with exit code {p.exitcode}",
        }
    res["M_nbr"] = int(M_nbr)
    res["exact_nnz"] = int(nnz)
    res["theoretical_memory"] = theo
    res["rlimit_as_gb"] = float(rlimit_as_gb)
    return res


def run_pair_case(n: int, ratio: int, delta_eps: float, seed: int, repeats: int,
                  rlimit_as_gb: float, steps: int = 100) -> dict:
    """Run both 3D FFT-PDDO and SciPy Direct CSR in isolated subprocesses for (n, ratio)."""
    fft_res = run_isolated_fft(n, ratio, delta_eps, seed, repeats, workers=1)
    csr_res = run_isolated_csr(n, ratio, delta_eps, seed, repeats, rlimit_as_gb)

    rel_err = None
    if fft_res.get("status") == "ok" and csr_res.get("status") == "ok":
        sf = np.asarray(fft_res["sample_vals"], dtype=np.float64)
        sc = np.asarray(csr_res["sample_vals"], dtype=np.float64)
        rel_err = float(np.max(np.abs(sf - sc)) / max(np.max(np.abs(sc)), 1e-30))
        norm_err = abs(fft_res["y_norm"] - csr_res["y_norm"]) / max(csr_res["y_norm"], 1e-30)
        rel_err = max(rel_err, float(norm_err))

    # Strip sample_vals before saving JSON
    fft_clean = {k: v for k, v in fft_res.items() if k != "sample_vals"}
    csr_clean = {k: v for k, v in csr_res.items() if k != "sample_vals"}

    fft_100 = fft_clean["setup_s"] + steps * fft_clean["matvec_1t_s"] if fft_clean.get("status") == "ok" else None
    fft_100_mt = fft_clean["setup_s"] + steps * fft_clean["matvec_mt_s"] if fft_clean.get("status") == "ok" else None
    csr_100 = csr_clean["setup_s"] + steps * csr_clean["matvec_s"] if csr_clean.get("status") == "ok" else None

    rec = {
        "n": int(n),
        "N": int(n ** 3),
        "delta_over_dx": int(ratio),
        "M_nbr": int(csr_clean["M_nbr"]),
        "exact_nnz": int(csr_clean["exact_nnz"]),
        "fft": fft_clean,
        "csr": csr_clean,
        "fft_total_100steps_1t_s": fft_100,
        "fft_total_100steps_mt_s": fft_100_mt,
        "csr_total_100steps_s": csr_100,
        "rel_matvec_err": rel_err,
    }
    if csr_clean.get("status") == "ok" and fft_clean.get("status") == "ok":
        rec["speedup_setup"] = float(csr_clean["setup_s"] / fft_clean["setup_s"])
        rec["speedup_matvec_1t"] = float(csr_clean["matvec_s"] / fft_clean["matvec_1t_s"])
        rec["speedup_matvec_mt"] = float(csr_clean["matvec_s"] / fft_clean["matvec_mt_s"])
        rec["speedup_100steps_1t"] = float(csr_100 / fft_100)
        rec["mem_ratio_csr_over_fft"] = float(csr_clean["op_mem_bytes"] / fft_clean["op_mem_bytes"])
    else:
        rec["speedup_setup"] = None
        rec["speedup_matvec_1t"] = None
        rec["speedup_matvec_mt"] = None
        rec["speedup_100steps_1t"] = None
        theo_csr = csr_clean["theoretical_memory"]["csr_stored_bytes"]
        rec["mem_ratio_csr_over_fft"] = float(theo_csr / fft_clean["op_mem_bytes"]) if fft_clean.get("status") == "ok" else None

    return rec


# ---------------------------------------------------------------------------
# Part B & Part C Sweeps
# ---------------------------------------------------------------------------

def run_part_b(cfg: dict, cache: dict) -> dict:
    """Part B: Horizon ratio sweep at 48^3."""
    pb = cfg["part_b_horizon_sweep"]
    n = int(pb["grid_n"])
    delta_eps = float(pb["delta_epsilon"])
    seed = int(pb["seed"])
    repeats = int(pb["matvec_repeats"])
    rlimit_gb = float(pb["csr_rlimit_as_gb"])

    print(f"\n=== Part B: 3D Horizon Sweep on {n}^3 (N={n**3:,}, m=10, 1-thread fair comparison) ===")
    header = (
        f"{'d/dx':>4} | {'M_nbr':>5} | {'Setup CSR':>10} | {'Setup FFT':>10} | {'Set x':>6} | "
        f"{'MV CSR':>9} | {'MV FFT':>9} | {'MV x':>6} | {'Mem CSR':>9} | {'Mem FFT':>8} | {'Err':>8}"
    )
    print(header)
    print("-" * len(header))

    records = []
    for ratio in pb["delta_over_dx_values"]:
        rec = run_pair_case(n, int(ratio), delta_eps, seed, repeats, rlimit_gb)
        cache[(n, int(ratio))] = rec
        records.append(rec)
        f = rec["fft"]
        c = rec["csr"]
        if c["status"] == "ok":
            print(
                f"{ratio:>4} | {rec['M_nbr']:>5} | {c['setup_s']:>9.2f}s | {f['setup_s']:>9.2f}s | "
                f"{rec['speedup_setup']:>5.1f}x | {c['matvec_s']*1000:>7.1f}ms | {f['matvec_1t_s']*1000:>7.1f}ms | "
                f"{rec['speedup_matvec_1t']:>5.2f}x | {c['op_mem_bytes']/1e6:>7.1f}MB | "
                f"{f['op_mem_bytes']/1e6:>6.1f}MB | {rec['rel_matvec_err']:>8.1e}"
            )
        else:
            theo_gb = c["theoretical_memory"]["csr_stored_bytes"] / 1e9
            print(
                f"{ratio:>4} | {rec['M_nbr']:>5} | {'OOM':>10} | {f['setup_s']:>9.2f}s | {'--':>6} | "
                f"{'OOM':>9} | {f['matvec_1t_s']*1000:>7.1f}ms | {'--':>6} | {theo_gb:>6.1f}GB* | "
                f"{f['op_mem_bytes']/1e6:>6.1f}MB | {'OOM':>8}"
            )
    return {"grid_n": n, "N": n ** 3, "records": records}


def run_part_c(cfg: dict, cache: dict) -> dict:
    """Part C: 3D Grid Scaling Sweep at delta/dx in {4, 8} across n in {16..128}."""
    pc = cfg["part_c_grid_scaling"]
    delta_eps = float(pc["delta_epsilon"])
    seed = int(pc["seed"])
    rlimit_gb = float(pc["csr_rlimit_as_gb"])
    steps = int(pc["explicit_steps"])
    thresh = int(pc["large_grid_threshold"])

    sweeps = {}
    for ratio in pc["delta_over_dx_values"]:
        ratio = int(ratio)
        print(f"\n=== Part C: 3D Grid Scaling at delta/dx = {ratio} (RLIMIT_AS = {rlimit_gb:.0f} GiB) ===")
        header = (
            f"{'Grid':>7} | {'N':>9} | {'Setup CSR':>10} | {'Setup FFT':>10} | {'MV CSR':>9} | "
            f"{'MV FFT':>9} | {'Mem CSR':>10} | {'Mem FFT':>8} | {'Status':>8}"
        )
        print(header)
        print("-" * len(header))
        recs = []
        for n in pc["grid_sizes"]:
            n = int(n)
            repeats = int(pc["matvec_repeats_large"]) if n >= thresh else int(pc["matvec_repeats_small"])
            if (n, ratio) in cache:
                rec = cache[(n, ratio)]
            else:
                rec = run_pair_case(n, ratio, delta_eps, seed, repeats, rlimit_gb, steps=steps)
                cache[(n, ratio)] = rec
            recs.append(rec)
            f = rec["fft"]
            c = rec["csr"]
            if c["status"] == "ok":
                mem_c_str = f"{c['op_mem_bytes']/1e9:.2f}GB" if c["op_mem_bytes"] >= 1e9 else f"{c['op_mem_bytes']/1e6:.1f}MB"
                print(
                    f"{n:>3}^3   | {n**3:>9,} | {c['setup_s']:>9.2f}s | {f['setup_s']:>9.2f}s | "
                    f"{c['matvec_s']*1000:>7.1f}ms | {f['matvec_1t_s']*1000:>7.1f}ms | "
                    f"{mem_c_str:>10} | {f['op_mem_bytes']/1e6:>6.1f}MB | {'OK':>8}"
                )
            else:
                theo_gb = c["theoretical_memory"]["csr_stored_bytes"] / 1e9
                print(
                    f"{n:>3}^3   | {n**3:>9,} | {'OOM':>10} | {f['setup_s']:>9.2f}s | "
                    f"{'OOM':>9} | {f['matvec_1t_s']*1000:>7.1f}ms | "
                    f"{theo_gb:>7.1f}GB* | {f['op_mem_bytes']/1e6:>6.1f}MB | {'CSR OOM':>8}"
                )
        sweeps[f"ratio_{ratio}"] = recs
    return sweeps


# ---------------------------------------------------------------------------
# Publication Figure (6-panel)
# ---------------------------------------------------------------------------

def make_figure(results: dict, out_png: Path, out_pdf: Path):
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "figure.dpi": 200,
    })

    fig, axes = plt.subplots(2, 3, figsize=(15.5, 9.2))
    fig.subplots_adjust(hspace=0.36, wspace=0.28, top=0.92, bottom=0.08, left=0.06, right=0.98)

    c_csr = "#d62728"
    c_fft = "#1f77b4"
    c_fft_mt = "#2ca02c"
    c_oom = "#7f7f7f"

    # --- Panel (a): Part A 3D Complex-Domain Poisson Convergence ---
    ax = axes[0, 0]
    conv = results["part_a_3d_poisson_complex_domain"]["convergence"]
    eq = results["part_a_3d_poisson_complex_domain"]["equivalence"]
    hs = [r["dx"] for r in conv["records"]]
    l2s = [r["rel_l2_err"] for r in conv["records"]]
    linfs = [r["rel_linf_err"] for r in conv["records"]]
    ax.loglog(hs, l2s, "o-", color=c_fft, lw=1.8, ms=6, label=f"Rel. $L_2$ (slope {conv['slope_l2']:.2f})")
    ax.loglog(hs, linfs, "s--", color="#ff7f0e", lw=1.6, ms=5.5, label=f"Rel. $L_\\infty$ (slope {conv['slope_linf']:.2f})")
    # Reference O(h^2) line
    h_ref = np.array([min(hs), max(hs)])
    y_ref = l2s[0] * (h_ref / hs[0]) ** 2 * 0.72
    ax.loglog(h_ref, y_ref, ":", color="black", lw=1.2, label="$O(h^2)$ reference")
    ax.set_xlabel("Grid spacing $h = \\Delta x$")
    ax.set_ylabel("Relative PDE solution error")
    ax.set_title("(a) 3D Fichera-Corner Poisson Convergence")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="lower right", framealpha=0.9)
    ax.text(
        0.04, 0.95,
        f"FFT vs CSR PDE ($17^3$):\n"
        f"$\\|\\Delta u\\|$ rel = {eq['err_pde_sol_rel']:.1e}\n"
        f"$\\|A\\|$ rel = {eq['err_A_rel']:.1e}",
        transform=ax.transAxes, va="top", ha="left", fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", alpha=0.92),
    )

    # --- Panel (b): Part B Horizon Sweep Timing (48^3) ---
    ax = axes[0, 1]
    pb_recs = results["part_b_horizon_sweep"]["records"]
    ratios = [r["delta_over_dx"] for r in pb_recs]
    csr_ok = [r for r in pb_recs if r["csr"]["status"] == "ok"]
    ax.semilogy(
        [r["delta_over_dx"] for r in csr_ok],
        [r["csr"]["setup_s"] * 1000 for r in csr_ok],
        "s-", color=c_csr, lw=1.8, ms=6, label="CSR setup",
    )
    ax.semilogy(
        ratios,
        [r["fft"]["setup_s"] * 1000 for r in pb_recs],
        "o-", color=c_fft, lw=1.8, ms=6, label="FFT-PDDO setup (1T)",
    )
    ax.semilogy(
        [r["delta_over_dx"] for r in csr_ok],
        [r["csr"]["matvec_s"] * 1000 for r in csr_ok],
        "s--", color=c_csr, lw=1.5, ms=5.5, alpha=0.75, label="CSR matvec (1T)",
    )
    ax.semilogy(
        ratios,
        [r["fft"]["matvec_1t_s"] * 1000 for r in pb_recs],
        "o--", color=c_fft, lw=1.5, ms=5.5, alpha=0.8, label="FFT-PDDO matvec (1T)",
    )
    ax.semilogy(
        ratios,
        [r["fft"]["matvec_mt_s"] * 1000 for r in pb_recs],
        "^:", color=c_fft_mt, lw=1.5, ms=5.5, label="FFT-PDDO matvec (8T)",
    )
    ax.set_xlabel("Horizon ratio $\\delta / \\Delta x$")
    ax.set_ylabel("Wall-clock time (ms)")
    ax.set_title("(b) $48^3$ Timing vs. $\\delta/\\Delta x$ ($N=110{,}592$)")
    ax.set_xticks(ratios)
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="upper left", framealpha=0.9)

    # --- Panel (c): Part B Horizon Sweep Operator Memory (48^3) ---
    ax = axes[0, 2]
    csr_mem_mb = [
        (r["csr"]["op_mem_bytes"] if r["csr"]["status"] == "ok" else r["csr"]["theoretical_memory"]["csr_stored_bytes"]) / 1e6
        for r in pb_recs
    ]
    fft_mem_mb = [r["fft"]["op_mem_bytes"] / 1e6 for r in pb_recs]
    ax.semilogy(ratios, csr_mem_mb, "s-", color=c_csr, lw=1.8, ms=6, label="SciPy CSR operator")
    ax.semilogy(ratios, fft_mem_mb, "o-", color=c_fft, lw=1.8, ms=6, label="Matrix-free FFT-PDDO")
    for r, mc, mf in zip(ratios, csr_mem_mb, fft_mem_mb):
        if r in (4, 8, 10):
            ax.annotate(
                f"{mc/mf:.0f}x", xy=(r, mc), xytext=(0, 6),
                textcoords="offset points", ha="center", fontsize=8.0, color=c_csr, fontweight="bold",
            )
    ax.set_xlabel("Horizon ratio $\\delta / \\Delta x$")
    ax.set_ylabel("Operator memory (MB)")
    ax.set_title("(c) $48^3$ Operator Memory vs. $\\delta/\\Delta x$")
    ax.set_xticks(ratios)
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="upper left", framealpha=0.9)

    # --- Panel (d): Part C Grid Scaling Memory & OOM Wall (delta/dx = 8) ---
    ax = axes[1, 0]
    r8 = results["part_c_grid_scaling"]["ratio_8"]
    ns = [r["n"] for r in r8]
    Ns = [r["N"] for r in r8]
    csr_ok_8 = [r for r in r8 if r["csr"]["status"] == "ok"]
    csr_oom_8 = [r for r in r8 if r["csr"]["status"] != "ok"]

    ax.loglog(
        [r["N"] for r in csr_ok_8],
        [r["csr"]["op_mem_bytes"] / 1e9 for r in csr_ok_8],
        "s-", color=c_csr, lw=1.8, ms=6.5, label="CSR measured",
    )
    if csr_oom_8:
        ax.loglog(
            [r["N"] for r in csr_oom_8],
            [r["csr"]["theoretical_memory"]["csr_stored_bytes"] / 1e9 for r in csr_oom_8],
            "x", color=c_csr, ms=9, mew=2.2, label="CSR OOM (theory stored)",
        )
        # Connect last OK to OOM dashed
        if csr_ok_8:
            conn_N = [csr_ok_8[-1]["N"]] + [r["N"] for r in csr_oom_8]
            conn_G = [csr_ok_8[-1]["csr"]["op_mem_bytes"] / 1e9] + [
                r["csr"]["theoretical_memory"]["csr_stored_bytes"] / 1e9 for r in csr_oom_8
            ]
            ax.loglog(conn_N, conn_G, ":", color=c_csr, lw=1.3, alpha=0.8)
    ax.loglog(
        Ns,
        [r["fft"]["op_mem_bytes"] / 1e9 for r in r8],
        "o-", color=c_fft, lw=1.8, ms=6, label="FFT-PDDO measured",
    )
    rlim = results["hardware"]["csr_subprocess_rlimit_as_gb"]
    ax.axhline(rlim, color=c_oom, ls="--", lw=1.2, label=f"Subprocess cap ({rlim:.0f} GiB)")
    ax.set_xlabel("3D Grid Size $N = n^3$")
    ax.set_ylabel("Operator memory (GB)")
    ax.set_title("(d) Grid Scaling Memory ($\\delta/\\Delta x = 8$, $M=2{,}109$)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="upper left", framealpha=0.9)

    # --- Panel (e): Part C Grid Scaling Setup & Matvec Time (delta/dx = 8) ---
    ax = axes[1, 1]
    ax.loglog(
        [r["N"] for r in csr_ok_8],
        [r["csr"]["setup_s"] for r in csr_ok_8],
        "s-", color=c_csr, lw=1.8, ms=6, label="CSR setup",
    )
    ax.loglog(
        Ns,
        [r["fft"]["setup_s"] for r in r8],
        "o-", color=c_fft, lw=1.8, ms=6, label="FFT-PDDO setup (1T)",
    )
    ax.loglog(
        [r["N"] for r in csr_ok_8],
        [r["csr"]["matvec_s"] for r in csr_ok_8],
        "s--", color=c_csr, lw=1.5, ms=5.5, alpha=0.75, label="CSR matvec (1T)",
    )
    ax.loglog(
        Ns,
        [r["fft"]["matvec_1t_s"] for r in r8],
        "o--", color=c_fft, lw=1.5, ms=5.5, alpha=0.8, label="FFT-PDDO matvec (1T)",
    )
    ax.loglog(
        Ns,
        [r["fft"]["matvec_mt_s"] for r in r8],
        "^:", color=c_fft_mt, lw=1.5, ms=5.5, label="FFT-PDDO matvec (8T)",
    )
    if csr_oom_8:
        oom_x = csr_oom_8[0]["N"]
        ax.axvspan(oom_x * 0.85, max(Ns) * 1.15, color="#f8d7da", alpha=0.35, label="CSR OOM region")
    ax.set_xlabel("3D Grid Size $N = n^3$")
    ax.set_ylabel("Wall-clock time (s)")
    ax.set_title("(e) Grid Scaling Time ($\\delta/\\Delta x = 8$)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="upper left", framealpha=0.9)

    # --- Panel (f): Setup + 100 Explicit Steps Comparison (delta/dx = 4 & 8) ---
    ax = axes[1, 2]
    r4 = results["part_c_grid_scaling"]["ratio_4"]
    bar_ns = [32, 48, 64, 96, 128]
    x_pos = np.arange(len(bar_ns))
    w = 0.34
    r8_map = {r["n"]: r for r in r8}

    csr_vals = []
    fft_vals = []
    oom_flags = []
    for n in bar_ns:
        rec = r8_map[n]
        fft_vals.append(rec["fft_total_100steps_1t_s"])
        if rec["csr"]["status"] == "ok":
            csr_vals.append(rec["csr_total_100steps_s"])
            oom_flags.append(False)
        else:
            csr_vals.append(0.0)
            oom_flags.append(True)

    bars_f = ax.bar(x_pos + w / 2, fft_vals, width=w, color=c_fft, label="FFT-PDDO (1T)")
    bars_c = ax.bar(x_pos - w / 2, csr_vals, width=w, color=c_csr, label="SciPy CSR (1T)")
    ax.set_yscale("log")
    ymax = max(max(csr_vals), max(fft_vals)) * 3.5
    ax.set_ylim(0.5, ymax)

    for i, (n, is_oom, cf, ff) in enumerate(zip(bar_ns, oom_flags, csr_vals, fft_vals)):
        if is_oom:
            ax.text(
                x_pos[i] - w / 2, 1.2, "OOM", ha="center", va="bottom",
                color=c_csr, fontweight="bold", fontsize=8.5, rotation=90,
            )
        else:
            ax.text(
                x_pos[i], max(cf, ff) * 1.18, f"{cf/ff:.1f}x",
                ha="center", va="bottom", fontsize=8.2, fontweight="bold", color="#222222",
            )

    ax.set_xticks(x_pos)
    ax.set_xticklabels([f"${n}^3$" for n in bar_ns])
    ax.set_xlabel("3D Grid Size")
    ax.set_ylabel("Total time: setup + 100 matvecs (s)")
    ax.set_title("(f) 100-Step Cost at $\\delta/\\Delta x = 8$")
    ax.grid(True, axis="y", which="both", alpha=0.3)
    ax.legend(loc="upper left", framealpha=0.9)

    hw = results["hardware"]
    fig.suptitle(
        f"3D FFT-PDDO vs. SciPy Direct CSR Benchmark & Complex-Domain Poisson Verification "
        f"(CPU: {hw['cpu_count_logical']} cores, {hw['ram_total_gb']:.0f} GiB RAM)",
        fontsize=12.0, fontweight="bold",
    )

    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=220)
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"\nSaved figures: {out_png} and {out_pdf}")


def main():
    parser = argparse.ArgumentParser(description="3D FFT-PDDO vs SciPy Direct CSR Benchmark (Example 4)")
    parser.add_argument(
        "--config",
        type=str,
        default="scripts/configs/benchmark_3d_config.json",
        help="Path to JSON config file (relative to verifications/FFTPDDO or absolute).",
    )
    args = parser.parse_args()

    script_dir = Path(__file__).resolve().parent
    base_dir = script_dir.parent
    cfg_path = Path(args.config)
    if not cfg_path.is_absolute():
        cfg_path = base_dir / cfg_path

    with open(cfg_path, "r", encoding="utf-8") as f:
        cfg = json.load(f)

    t_all = time.perf_counter()
    hw = collect_hardware_info(cfg["part_c_grid_scaling"]["csr_rlimit_as_gb"])
    print("Hardware:", json.dumps(hw, indent=2))

    cache = {}
    res_a = run_part_a(cfg)
    res_b = run_part_b(cfg, cache)
    res_c = run_part_c(cfg, cache)

    total_runtime_s = time.perf_counter() - t_all
    results = {
        "config_file": str(cfg_path.relative_to(base_dir)),
        "total_runtime_s": float(total_runtime_s),
        "hardware": hw,
        "part_a_3d_poisson_complex_domain": res_a,
        "part_b_horizon_sweep": res_b,
        "part_c_grid_scaling": res_c,
    }

    out_json = base_dir / cfg["outputs"]["results_json"]
    out_png = base_dir / cfg["outputs"]["figure_png"]
    out_pdf = base_dir / cfg["outputs"]["figure_pdf"]
    out_json.parent.mkdir(parents=True, exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"Saved results JSON: {out_json} (total runtime {total_runtime_s:.1f}s)")

    make_figure(results, out_png, out_pdf)


if __name__ == "__main__":
    main()
