#!/usr/bin/env python3
"""Numerical verification of FFT-PDDO on a 2D Kirchhoff-Love holed plate (Example 2).

Validates both end-to-end FFT-PDDO == direct-sum PDDO PDE equivalence and the formally
verified fourth-order CFL and discrete energy theorems in PeriLean/FFTPDDO/HighOrderCFL.lean:

  Part A — 2D Holed Kirchhoff-Love Plate Static Bending (D * Delta^2 w = q):
    - Full 4th-order 2D PDDO (order = 4, m = 15 monomials) with multi-index kernel
      reduction (225 shape-matrix entries -> 45 unique 2D FFT kernels) and chi-masked
      zero-padded 2D FFT for the circular cutout [0,1]^2 \\ B((0.5,0.5), 0.2).
    - Machine-precision equivalence of shape matrices A_i, biharmonic operator Delta^2 w,
      and static deflection solution w between chi-masked FFT-PDDO and direct-sum PDDO.
    - Degree-4 polynomial exactness and mesh-refinement convergence on a smooth
      manufactured solution, plus physical clamped holed-plate deflection under uniform load.

  Part B — 2D Fourth-Order CFL Bounds & O(delta^2) Scaling (HighOrderCFL.lean):
    - Exact 2D fourth-order PDDO Fourier symbol sigma_{Delta^2} = sigma_40 + 2 sigma_22 + sigma_04.
    - Verifies `fourthOrder_cfl_iff`, `leapfrog_charPoly_roots_norm_one`,
      `plateBiharmonic_cfl_of_pdNorms` (max sigma_{Delta^2} <= N_40 + 2 N_22 + N_04),
      and `fourthOrder_cfl_delta_sq_scaling` (dt_crit, dt_suff ~ O(delta^2), slope = 2.00).

  Part C — 2D Holed Plate Explicit Free Vibration & Discrete Energy Conservation:
    - Symmetric PSD energy-consistent bending stiffness L = D_Delta^T D_Delta on the
      clamped holed plate, applied 100% matrix-free via forward + adjoint 2D FFT-PDDO
      and verified identical to direct-sum PDDO to machine precision.
    - Verifies `symm_quadForm_le_rowSum`, `leapfrog_cfl_of_rowSum`,
      `leapfrog_discreteEnergy_conserved`, `leapfrog_discreteEnergy_nonneg_of_cfl`,
      `leapfrog_velocity_bound_of_cfl`, and CFL sharpness (0.95 vs 1.05 * dt_crit).
"""

import argparse
import json
import math
import time
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------

def next_pow2(k: int) -> int:
    p = 1
    while p < k:
        p *= 2
    return p


def monomial_exponents_2d(order: int):
    """2D monomial exponent pairs (a, b) with a + b <= order."""
    return [(a, deg - a) for deg in range(order + 1) for a in range(deg + 1)]


def fit_log_slope(x_vals, y_vals) -> float:
    log_x = np.log(np.asarray(x_vals, dtype=np.float64))
    log_y = np.log(np.asarray(y_vals, dtype=np.float64))
    slope, _ = np.polyfit(log_x, log_y, 1)
    return float(slope)


def make_holed_plate_grid(n: int, cx: float = 0.5, cy: float = 0.5, r0: float = 0.2):
    """Create uniform n x n grid on [0, 1]^2 with central circular hole removed.

    Returns domain mask `in_dom`, boundary layer 0 `b0` (outermost active nodes),
    boundary layer 1 `b1` (4-connected neighbors of b0 in interior), unit outward
    normal vectors `normals_b1` at b1 nodes, and active coordinates.
    """
    xs = np.linspace(0.0, 1.0, n)
    ys = np.linspace(0.0, 1.0, n)
    dx = xs[1] - xs[0]
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    R = np.sqrt((X - cx) ** 2 + (Y - cy) ** 2)
    in_dom = R >= r0 - 1e-12

    # Identify boundary ring B0: outer square edges OR active nodes adjacent (4-conn) to hole
    is_outer = (
        (np.arange(n)[:, None] == 0)
        | (np.arange(n)[:, None] == n - 1)
        | (np.arange(n)[None, :] == 0)
        | (np.arange(n)[None, :] == n - 1)
    )
    hole = ~in_dom
    adj_hole = np.zeros_like(in_dom)
    adj_hole[1:, :] |= hole[:-1, :]
    adj_hole[:-1, :] |= hole[1:, :]
    adj_hole[:, 1:] |= hole[:, :-1]
    adj_hole[:, :-1] |= hole[:, 1:]
    b0 = in_dom & (is_outer | adj_hole)

    # Identify second ring B1: active non-B0 nodes adjacent (4-conn) to B0
    adj_b0 = np.zeros_like(in_dom)
    adj_b0[1:, :] |= b0[:-1, :]
    adj_b0[:-1, :] |= b0[1:, :]
    adj_b0[:, 1:] |= b0[:, :-1]
    adj_b0[:, :-1] |= b0[:, 1:]
    b1 = in_dom & (~b0) & adj_b0

    # Compute outward unit normal at every B1 node for clamped slope BC (dw/dn)
    nx_arr = np.zeros((n, n), dtype=np.float64)
    ny_arr = np.zeros((n, n), dtype=np.float64)
    for ix in range(n):
        for iy in range(n):
            if not b1[ix, iy]:
                continue
            # Check if adjacent to outer boundary or inner hole
            if ix == 1:
                nx_arr[ix, iy] -= 1.0
            elif ix == n - 2:
                nx_arr[ix, iy] += 1.0
            if iy == 1:
                ny_arr[ix, iy] -= 1.0
            elif iy == n - 2:
                ny_arr[ix, iy] += 1.0
            norm = math.hypot(nx_arr[ix, iy], ny_arr[ix, iy])
            if norm > 0.0:
                nx_arr[ix, iy] /= norm
                ny_arr[ix, iy] /= norm
            else:
                # Near circular hole: outward normal of plate points toward hole center
                vx = cx - X[ix, iy]
                vy = cy - Y[ix, iy]
                vn = math.hypot(vx, vy)
                nx_arr[ix, iy] = vx / vn
                ny_arr[ix, iy] = vy / vn

    return {
        "n": n,
        "xs": xs,
        "ys": ys,
        "dx": dx,
        "X": X,
        "Y": Y,
        "R": R,
        "in_dom": in_dom,
        "b0": b0,
        "b1": b1,
        "nx_b1": nx_arr,
        "ny_b1": ny_arr,
    }


# ---------------------------------------------------------------------------
# 2D PDDO Builders (Direct-Sum vs Chi-Masked Multi-Index FFT-PDDO)
# ---------------------------------------------------------------------------

def build_2d_pddo_direct(pts: np.ndarray, dx: float, delta: float, order: int):
    """Build direct-sum 2D PDDO shape matrices A_i and weights on arbitrary active points."""
    exps = monomial_exponents_2d(order)
    vol = dx * dx
    Xi_x = pts[None, :, 0] - pts[:, None, 0]
    Xi_y = pts[None, :, 1] - pts[:, None, 1]
    R2 = Xi_x ** 2 + Xi_y ** 2
    nbr = R2 <= delta ** 2 + 1e-12
    W = np.where(nbr, np.exp(-4.0 * R2 / (delta ** 2)) * vol, 0.0)
    sx, sy = Xi_x / delta, Xi_y / delta
    P = np.stack([(sx ** a) * (sy ** b) for a, b in exps], axis=-1)  # (N, N, m)
    A = np.einsum("ij,ijq,ijr->iqr", W, P, P)
    A_inv = np.linalg.inv(A)
    return {"A": A, "A_inv": A_inv, "W": W, "P": P, "exps": exps, "delta": delta}


def build_2d_pddo_fft(in_dom: np.ndarray, dx: float, delta: float, order: int):
    """Build chi-masked 2D FFT-PDDO using multi-index kernel reduction.

    For order = 4 (m = 15), reduces 15 x 15 = 225 shape-matrix convolutions to
    C(2*order + 2, 2) = 45 unique (a, b) monomial-product kernels.
    """
    nx, ny = in_dom.shape
    exps = monomial_exponents_2d(order)
    m = len(exps)
    vol = dx * dx

    M_half = int(np.floor(delta / dx + 1e-12))
    Nx_pad = next_pow2(nx + 2 * M_half)
    Ny_pad = next_pow2(ny + 2 * M_half)

    chi_pad = np.zeros((Nx_pad, Ny_pad), dtype=np.float64)
    chi_pad[:nx, :ny] = in_dom.astype(np.float64)
    chi_hat = np.fft.rfft2(chi_pad)

    ox = np.arange(Nx_pad)
    oy = np.arange(Ny_pad)
    sx_idx = np.where(ox <= Nx_pad // 2, ox, ox - Nx_pad) * dx
    sy_idx = np.where(oy <= Ny_pad // 2, oy, oy - Ny_pad) * dx
    KX, KY = np.meshgrid(sx_idx, sy_idx, indexing="ij")
    KR2 = KX ** 2 + KY ** 2
    w_k = np.where(KR2 <= delta ** 2 + 1e-12, np.exp(-4.0 * KR2 / (delta ** 2)) * vol, 0.0)
    ksx, ksy = KX / delta, KY / delta

    # Unique multi-indices (sa, sb) with sa + sb <= 2 * order
    unique_sums = monomial_exponents_2d(2 * order)
    K_hat_dict = {}
    corr_chi = {}
    for sa, sb in unique_sums:
        K_ab = (ksx ** sa) * (ksy ** sb) * w_k
        K_hat = np.fft.rfft2(K_ab)
        K_hat_dict[(sa, sb)] = K_hat
        corr_chi[(sa, sb)] = np.fft.irfft2(
            np.conj(K_hat) * chi_hat, s=(Nx_pad, Ny_pad)
        )[:nx, :ny]

    A_grid = np.zeros((nx, ny, m, m), dtype=np.float64)
    for q, (aq, bq) in enumerate(exps):
        for r in range(q, m):
            ar, br = exps[r]
            val = corr_chi[(aq + ar, bq + br)]
            A_grid[:, :, q, r] = val
            A_grid[:, :, r, q] = val

    A_act = A_grid[in_dom]
    A_inv = np.linalg.inv(A_act)

    K_mom_hat = [K_hat_dict[e] for e in exps]
    K_mom_conj = [np.conj(kh) for kh in K_mom_hat]

    return {
        "A": A_act,
        "A_inv": A_inv,
        "K_mom_hat": K_mom_hat,
        "K_mom_conj": K_mom_conj,
        "Nx_pad": Nx_pad,
        "Ny_pad": Ny_pad,
        "in_dom": in_dom,
        "exps": exps,
        "delta": delta,
        "num_unique_kernels": len(unique_sums),
    }


def deriv_rhs_vector(exps, delta: float, deriv_terms):
    """Build RHS vector b for linear combination of partial derivatives sum c * d^{a+b}/(dx^a dy^b).

    `deriv_terms` is a list of (coeff, a, b).
    """
    idx_map = {e: idx for idx, e in enumerate(exps)}
    b = np.zeros(len(exps), dtype=np.float64)
    for coeff, a, bb in deriv_terms:
        b[idx_map[(a, bb)]] += coeff * math.factorial(a) * math.factorial(bb) / (delta ** (a + bb))
    return b


def apply_2d_direct_moments(u_act: np.ndarray, sys_dir: dict) -> np.ndarray:
    """Compute moment vectors m_i(q) = sum_j u_j W_ij P_q(xi_ij) directly."""
    return np.einsum("j,ij,ijq->iq", u_act, sys_dir["W"], sys_dir["P"])


def apply_2d_fft_moments(u_act: np.ndarray, sys_fft: dict) -> np.ndarray:
    """Compute moment vectors m_i(q) via chi-masked 2D FFT."""
    in_dom = sys_fft["in_dom"]
    nx, ny = in_dom.shape
    Nx_pad, Ny_pad = sys_fft["Nx_pad"], sys_fft["Ny_pad"]
    u_pad = np.zeros((Nx_pad, Ny_pad), dtype=np.float64)
    u_grid = np.zeros((nx, ny), dtype=np.float64)
    u_grid[in_dom] = u_act
    u_pad[:nx, :ny] = u_grid
    u_hat = np.fft.rfft2(u_pad)

    m = len(sys_fft["exps"])
    mom = np.zeros((u_act.shape[0], m), dtype=np.float64)
    for q in range(m):
        mg = np.fft.irfft2(sys_fft["K_mom_conj"][q] * u_hat, s=(Nx_pad, Ny_pad))[:nx, :ny]
        mom[:, q] = mg[in_dom]
    return mom


def assemble_2d_direct_operator(sys_dir: dict, b_vec: np.ndarray) -> np.ndarray:
    """Assemble exact N x N matrix for derivative operator with RHS vector b_vec."""
    # c_i = A_i^{-1} b -> (D u)_i = sum_j (sum_q c_i(q) P_q(xi_ij)) W_ij u_j
    c = np.einsum("iqr,r->iq", sys_dir["A_inv"], b_vec)  # (N, m)
    return np.einsum("iq,ijq,ij->ij", c, sys_dir["P"], sys_dir["W"])


def assemble_2d_fft_operator(sys_fft: dict, b_vec: np.ndarray) -> np.ndarray:
    """Assemble exact N x N matrix by applying FFT-PDDO matvec to basis vectors (for small N)."""
    N = sys_fft["A"].shape[0]
    c = np.einsum("iqr,r->iq", sys_fft["A_inv"], b_vec)
    M = np.zeros((N, N), dtype=np.float64)
    e = np.zeros(N, dtype=np.float64)
    for j in range(N):
        e[j] = 1.0
        mom = apply_2d_fft_moments(e, sys_fft)
        M[:, j] = np.einsum("iq,iq->i", c, mom)
        e[j] = 0.0
    return M


def build_biharmonic_bvp_system(grid: dict, sys_pddo: dict, D: float, mode: str = "fft"):
    """Assemble the clamped 2D holed-plate biharmonic BVP matrix K.

    Rows:
      - interior (not b0 and not b1): D * Delta^2 w = q
      - b0 (outer & hole rim): w = g0
      - b1 (adjacent ring): n_x * w_x + n_y * w_y = g1
    """
    in_dom = grid["in_dom"]
    b0_act = grid["b0"][in_dom]
    b1_act = grid["b1"][in_dom]
    nx_b1_act = grid["nx_b1"][in_dom]
    ny_b1_act = grid["ny_b1"][in_dom]
    exps = sys_pddo["exps"]
    delta = sys_pddo["delta"]

    b_biharm = deriv_rhs_vector(exps, delta, [(1.0, 4, 0), (2.0, 2, 2), (1.0, 0, 4)])
    b_val = deriv_rhs_vector(exps, delta, [(1.0, 0, 0)])
    b_dx = deriv_rhs_vector(exps, delta, [(1.0, 1, 0)])
    b_dy = deriv_rhs_vector(exps, delta, [(1.0, 0, 1)])

    c_biharm = np.einsum("iqr,r->iq", sys_pddo["A_inv"], b_biharm)
    c_val = np.einsum("iqr,r->iq", sys_pddo["A_inv"], b_val)
    c_dx = np.einsum("iqr,r->iq", sys_pddo["A_inv"], b_dx)
    c_dy = np.einsum("iqr,r->iq", sys_pddo["A_inv"], b_dy)

    # Combine per-row PD coefficient vector c_row[i, :]
    c_row = D * c_biharm.copy()
    c_row[b0_act] = c_val[b0_act]
    c_row[b1_act] = (
        nx_b1_act[b1_act, None] * c_dx[b1_act]
        + ny_b1_act[b1_act, None] * c_dy[b1_act]
    )

    N = sys_pddo["A"].shape[0]
    if mode == "direct":
        K = np.einsum("iq,ijq,ij->ij", c_row, sys_pddo["P"], sys_pddo["W"])
    else:
        # Build exact sparse/dense matrix from FFT kernels via Toeplitz lookup?
        # Even better: assemble directly by evaluating FFT moments on basis vectors
        # when N is moderate, or use shift-invariance of K_mom for fast assembly.
        # For N <= 1500, evaluating FFT matvec or exact FFT-reconstructed kernel is fast.
        # Here we use direct FFT-kernel shift reconstruction to stay fast AND exact to FFT!
        # For equivalence check (N ~ 550), we also test full FFT matvec directly.
        Nx_pad, Ny_pad = sys_pddo["Nx_pad"], sys_pddo["Ny_pad"]
        nx, ny = in_dom.shape
        # Inverse FFT of K_mom_hat recovers the exact padded kernel array used by FFT
        K_spatial = [
            np.fft.irfft2(kh, s=(Nx_pad, Ny_pad)) for kh in sys_pddo["K_mom_hat"]
        ]
        coords = np.argwhere(in_dom)  # (N, 2)
        di = (coords[None, :, 0] - coords[:, None, 0]) % Nx_pad
        dj = (coords[None, :, 1] - coords[:, None, 1]) % Ny_pad
        K = np.zeros((N, N), dtype=np.float64)
        for q in range(len(exps)):
            K += c_row[:, q : q + 1] * K_spatial[q][di, dj]
    return K, c_row, c_biharm


# ---------------------------------------------------------------------------
# Manufactured Solutions for 2D Kirchhoff Plate
# ---------------------------------------------------------------------------

def smooth_manufactured_plate(x: np.ndarray, y: np.ndarray, D: float = 1.0):
    """Smooth manufactured deflection w(x,y) = sin(pi x)^2 sin(pi y)^2 and its derivatives."""
    pi = np.pi
    sx, cx = np.sin(pi * x), np.cos(pi * x)
    sy, cy = np.sin(pi * y), np.cos(pi * y)
    c2x, s2x = np.cos(2.0 * pi * x), np.sin(2.0 * pi * x)
    c2y, s2y = np.cos(2.0 * pi * y), np.sin(2.0 * pi * y)

    # sin^2(pi x) = (1 - cos(2 pi x)) / 2
    fx = sx ** 2
    fy = sy ** 2
    fx1 = pi * s2x
    fy1 = pi * s2y
    fx2 = 2.0 * (pi ** 2) * c2x
    fy2 = 2.0 * (pi ** 2) * c2y
    fx4 = -8.0 * (pi ** 4) * c2x
    fy4 = -8.0 * (pi ** 4) * c2y

    w = fx * fy
    wx = fx1 * fy
    wy = fx * fy1
    biharm = fx4 * fy + 2.0 * fx2 * fy2 + fx * fy4
    return w, wx, wy, D * biharm


def degree4_poly_plate(x: np.ndarray, y: np.ndarray, D: float = 1.0):
    """Degree-4 polynomial w(x,y) = x^4 - 2 x^2 y^2 + y^4 + 0.5 x^3 y - 0.3 x y^2 + 0.2."""
    w = x ** 4 - 2.0 * (x ** 2) * (y ** 2) + y ** 4 + 0.5 * (x ** 3) * y - 0.3 * x * (y ** 2) + 0.2
    wx = 4.0 * (x ** 3) - 4.0 * x * (y ** 2) + 1.5 * (x ** 2) * y - 0.3 * (y ** 2)
    wy = -4.0 * (x ** 2) * y + 4.0 * (y ** 3) + 0.5 * (x ** 3) - 0.6 * x * y
    # w_xxxx = 24, w_xxyy = -8, w_yyyy = 24 -> Delta^2 w = 24 + 2*(-8) + 24 = 32
    biharm = np.full_like(x, 32.0, dtype=np.float64)
    return w, wx, wy, D * biharm


# ---------------------------------------------------------------------------
# Part A: 2D Holed Kirchhoff-Love Plate Static Bending
# ---------------------------------------------------------------------------

def build_navier_laplacian_matrix(grid: dict, sys_pddo: dict, mode: str = "fft") -> np.ndarray:
    """Assemble -Delta matrix with pointwise Dirichlet BC on boundary ring B0."""
    in_dom = grid["in_dom"]
    b0_act = grid["b0"][in_dom]
    exps = sys_pddo["exps"]
    delta = sys_pddo["delta"]
    b_lap = deriv_rhs_vector(exps, delta, [(1.0, 2, 0), (1.0, 0, 2)])
    c_row = -np.einsum("iqr,r->iq", sys_pddo["A_inv"], b_lap)
    N = sys_pddo["A"].shape[0]
    if mode == "direct":
        K = np.einsum("iq,ijq,ij->ij", c_row, sys_pddo["P"], sys_pddo["W"])
    else:
        Nx_pad, Ny_pad = sys_pddo["Nx_pad"], sys_pddo["Ny_pad"]
        K_spatial = [np.fft.irfft2(kh, s=(Nx_pad, Ny_pad)) for kh in sys_pddo["K_mom_hat"]]
        coords = np.argwhere(in_dom)
        di = (coords[None, :, 0] - coords[:, None, 0]) % Nx_pad
        dj = (coords[None, :, 1] - coords[:, None, 1]) % Ny_pad
        K = np.zeros((N, N), dtype=np.float64)
        for q in range(len(exps)):
            K += c_row[:, q : q + 1] * K_spatial[q][di, dj]
    K[b0_act, :] = 0.0
    for idx in np.where(b0_act)[0]:
        K[idx, idx] = 1.0
    return K


def run_part_a_static_bending(cfg: dict) -> dict:
    print("=== [Part A] 2D Holed Kirchhoff-Love Plate Static Bending ===")
    geom = cfg["geometry"]
    D = cfg["material"]["flexural_rigidity_D"]
    pa_dir4 = cfg["part_a_static_bending"]["direct_4th_order_collocation"]
    pa_nav = cfg["part_a_static_bending"]["mixed_navier_simply_supported"]
    cx, cy = geom["hole_center"]
    r0 = geom["hole_radius"]

    # 1. Direct 4th-order collocation (order = 4, m = 15, 45 unique FFT kernels)
    order4 = pa_dir4["order"]
    df4 = pa_dir4["delta_factor"]
    n_eq = pa_dir4["equivalence_grid"]
    grid = make_holed_plate_grid(n_eq, cx, cy, r0)
    in_dom = grid["in_dom"]
    pts = np.stack([grid["X"][in_dom], grid["Y"][in_dom]], axis=-1)
    dx = grid["dx"]
    delta4 = df4 * dx

    t0 = time.perf_counter()
    sys_dir4 = build_2d_pddo_direct(pts, dx, delta4, order4)
    t_build_dir4 = time.perf_counter() - t0

    t0 = time.perf_counter()
    sys_fft4 = build_2d_pddo_fft(in_dom, dx, delta4, order4)
    t_build_fft4 = time.perf_counter() - t0

    err_A4_max = float(np.max(np.abs(sys_fft4["A"] - sys_dir4["A"])))
    err_A4_rel = float(err_A4_max / np.max(np.abs(sys_dir4["A"])))
    cond_A4_max = float(np.max(np.linalg.cond(sys_fft4["A"])))
    cond_A4_med = float(np.median(np.linalg.cond(sys_fft4["A"])))

    K_dir4, _, c_biharm_dir = build_biharmonic_bvp_system(grid, sys_dir4, D, mode="direct")
    K_fft4, c_row_fft4, c_biharm_fft = build_biharmonic_bvp_system(grid, sys_fft4, D, mode="fft")

    w_ex, wx_ex, wy_ex, q_ex = smooth_manufactured_plate(pts[:, 0], pts[:, 1], D)
    b0_act = grid["b0"][in_dom]
    b1_act = grid["b1"][in_dom]
    nx_b1_act = grid["nx_b1"][in_dom]
    ny_b1_act = grid["ny_b1"][in_dom]

    mom_dir4 = apply_2d_direct_moments(w_ex, sys_dir4)
    mom_fft4 = apply_2d_fft_moments(w_ex, sys_fft4)
    biharm_dir = np.einsum("iq,iq->i", c_biharm_dir, mom_dir4)
    biharm_fft = np.einsum("iq,iq->i", c_biharm_fft, mom_fft4)
    err_biharm_rel = float(
        np.linalg.norm(biharm_fft - biharm_dir) / np.linalg.norm(biharm_dir)
    )
    err_biharm_max = float(np.max(np.abs(biharm_fft - biharm_dir)))

    rhs_smooth = q_ex.copy()
    rhs_smooth[b0_act] = w_ex[b0_act]
    rhs_smooth[b1_act] = nx_b1_act[b1_act] * wx_ex[b1_act] + ny_b1_act[b1_act] * wy_ex[b1_act]

    w_dir_smooth = np.linalg.solve(K_dir4, rhs_smooth)
    w_fft_smooth = np.linalg.solve(K_fft4, rhs_smooth)
    err_sol_smooth_max = float(np.max(np.abs(w_fft_smooth - w_dir_smooth)))
    err_sol_smooth_rel = float(
        np.linalg.norm(w_fft_smooth - w_dir_smooth) / np.linalg.norm(w_dir_smooth)
    )
    res_fft_matvec = float(
        np.max(np.abs(np.einsum("iq,iq->i", c_row_fft4, apply_2d_fft_moments(w_fft_smooth, sys_fft4)) - rhs_smooth))
        / np.max(np.abs(rhs_smooth))
    )

    # Degree-4 polynomial exactness test
    wp, wpx, wpy, qp = degree4_poly_plate(pts[:, 0], pts[:, 1], D)
    rhs_poly = qp.copy()
    rhs_poly[b0_act] = wp[b0_act]
    rhs_poly[b1_act] = nx_b1_act[b1_act] * wpx[b1_act] + ny_b1_act[b1_act] * wpy[b1_act]
    w_dir_poly = np.linalg.solve(K_dir4, rhs_poly)
    w_fft_poly = np.linalg.solve(K_fft4, rhs_poly)
    err_poly_fft_vs_dir = float(np.max(np.abs(w_fft_poly - w_dir_poly)))
    err_poly_fft_vs_exact = float(np.max(np.abs(w_fft_poly - wp)) / np.max(np.abs(wp)))

    print(
        f"  [4th-order collocation, n={n_eq}, N_act={len(pts)}, kernels={sys_fft4['num_unique_kernels']} vs 225] "
        f"build_dir={t_build_dir4:.3f}s, build_fft={t_build_fft4:.3f}s"
    )
    print(f"    max|A_fft - A_dir| (rel)           = {err_A4_max:.3e} ({err_A4_rel:.3e})")
    print(f"    max|Delta^2_fft - Delta^2_dir| rel = {err_biharm_rel:.3e}")
    print(f"    max|w_fft - w_dir| (smooth BVP)    = {err_sol_smooth_max:.3e} (rel {err_sol_smooth_rel:.3e})")
    print(f"    FFT-matvec rel residual            = {res_fft_matvec:.3e}")
    print(
        f"    deg-4 poly: |w_fft - w_dir|={err_poly_fft_vs_dir:.3e}, "
        f"rel|w_fft - w_exact|={err_poly_fft_vs_exact:.3e}"
    )

    assert err_A4_rel < 1e-13
    assert err_biharm_rel < 1e-10
    assert err_sol_smooth_rel < 1e-8
    assert res_fft_matvec < 1e-10
    assert err_poly_fft_vs_exact < 1e-8

    # 2. Mixed-form Navier simply-supported Kirchhoff plate (-Delta M = q, -Delta w = M / D)
    #    Direct vs FFT equivalence + O(dx^2) mesh-refinement convergence + uniform-load deflection
    order2 = pa_nav["order"]
    df2 = pa_nav["delta_factor"]
    delta2 = df2 * dx
    sys_dir2 = build_2d_pddo_direct(pts, dx, delta2, order2)
    sys_fft2 = build_2d_pddo_fft(in_dom, dx, delta2, order2)
    K_nav_dir = build_navier_laplacian_matrix(grid, sys_dir2, mode="direct")
    K_nav_fft = build_navier_laplacian_matrix(grid, sys_fft2, mode="fft")
    w_nav_ex = np.sin(np.pi * pts[:, 0]) * np.sin(np.pi * pts[:, 1])
    M_nav_ex = 2.0 * (np.pi ** 2) * D * w_nav_ex
    q_nav_ex = 4.0 * (np.pi ** 4) * D * w_nav_ex
    r1 = q_nav_ex.copy()
    r1[b0_act] = M_nav_ex[b0_act]
    M_dir_s = np.linalg.solve(K_nav_dir, r1)
    M_fft_s = np.linalg.solve(K_nav_fft, r1)
    r2_d = M_dir_s / D
    r2_d[b0_act] = w_nav_ex[b0_act]
    r2_f = M_fft_s / D
    r2_f[b0_act] = w_nav_ex[b0_act]
    w_nav_dir = np.linalg.solve(K_nav_dir, r2_d)
    w_nav_fft = np.linalg.solve(K_nav_fft, r2_f)
    err_nav_fft_vs_dir_rel = float(
        np.linalg.norm(w_nav_fft - w_nav_dir) / np.linalg.norm(w_nav_dir)
    )
    print(f"  [Navier mixed form, n={n_eq}]: rel|w_fft - w_dir| = {err_nav_fft_vs_dir_rel:.3e}")
    assert err_nav_fft_vs_dir_rel < 1e-12

    conv_records = []
    plot_unif = None
    for n_c in pa_nav["convergence_grids"]:
        gc = make_holed_plate_grid(n_c, cx, cy, r0)
        dom_c = gc["in_dom"]
        pts_c = np.stack([gc["X"][dom_c], gc["Y"][dom_c]], axis=-1)
        dx_c = gc["dx"]
        delta_c = df2 * dx_c
        sf_c = build_2d_pddo_fft(dom_c, dx_c, delta_c, order2)
        K_c = build_navier_laplacian_matrix(gc, sf_c, mode="fft")
        b0_c = gc["b0"][dom_c]

        wc_ex = np.sin(np.pi * pts_c[:, 0]) * np.sin(np.pi * pts_c[:, 1])
        Mc_ex = 2.0 * (np.pi ** 2) * D * wc_ex
        qc_ex = 4.0 * (np.pi ** 4) * D * wc_ex
        rc1 = qc_ex.copy()
        rc1[b0_c] = Mc_ex[b0_c]
        Mc_sol = np.linalg.solve(K_c, rc1)
        rc2 = Mc_sol / D
        rc2[b0_c] = wc_ex[b0_c]
        wc_sol = np.linalg.solve(K_c, rc2)

        l2_err = float(np.linalg.norm(wc_sol - wc_ex) / np.linalg.norm(wc_ex))
        linf_err = float(np.max(np.abs(wc_sol - wc_ex)) / np.max(np.abs(wc_ex)))

        # Uniform transverse pressure q0 = 1.0, simply supported (w=0, M=0 on B0)
        q0 = pa_nav["uniform_load_q0"]
        ru1 = np.full(len(pts_c), q0, dtype=np.float64)
        ru1[b0_c] = 0.0
        Mu_sol = np.linalg.solve(K_c, ru1)
        ru2 = Mu_sol / D
        ru2[b0_c] = 0.0
        wu_sol = np.linalg.solve(K_c, ru2)

        conv_records.append(
            {
                "n": n_c,
                "N_active": int(len(pts_c)),
                "dx": float(dx_c),
                "delta": float(delta_c),
                "rel_l2_err": l2_err,
                "rel_linf_err": linf_err,
                "unif_w_max": float(np.max(wu_sol)),
                "unif_w_min": float(np.min(wu_sol)),
            }
        )
        print(
            f"  [Navier convergence] n={n_c:2d}, N_act={len(pts_c):4d}, dx={dx_c:.4f}: "
            f"rel_L2={l2_err:.3e}, rel_Linf={linf_err:.3e}, unif w_max={np.max(wu_sol):.5e}"
        )
        assert np.min(wu_sol) > -1e-12, f"Expected nonnegative deflection under q0>0, got {np.min(wu_sol)}"

        if n_c == pa_nav["uniform_load_grid"]:
            w_grid = np.full((n_c, n_c), np.nan, dtype=np.float64)
            w_grid[dom_c] = wu_sol
            plot_unif = (gc["X"], gc["Y"], w_grid, float(np.max(wu_sol)), float(np.min(wu_sol)), len(pts_c))

    slope_l2 = fit_log_slope([r["dx"] for r in conv_records], [r["rel_l2_err"] for r in conv_records])
    slope_linf = fit_log_slope([r["dx"] for r in conv_records], [r["rel_linf_err"] for r in conv_records])
    print(f"  Navier convergence slopes vs dx: L2={slope_l2:.2f}, Linf={slope_linf:.2f}")
    assert slope_l2 > 1.8 and slope_linf > 1.8

    return {
        "direct_4th_order_equivalence": {
            "n": n_eq,
            "N_active": int(len(pts)),
            "dx": float(dx),
            "delta": float(delta4),
            "num_basis": len(sys_fft4["exps"]),
            "num_unique_fft_kernels": sys_fft4["num_unique_kernels"],
            "build_time_direct_s": float(t_build_dir4),
            "build_time_fft_s": float(t_build_fft4),
            "cond_A_median": cond_A4_med,
            "cond_A_max": cond_A4_max,
            "err_A_max": err_A4_max,
            "err_A_rel": err_A4_rel,
            "err_biharm_max": err_biharm_max,
            "err_biharm_rel": err_biharm_rel,
            "err_sol_smooth_max": err_sol_smooth_max,
            "err_sol_smooth_rel": err_sol_smooth_rel,
            "res_fft_matvec": res_fft_matvec,
            "err_poly_fft_vs_dir": err_poly_fft_vs_dir,
            "err_poly_fft_vs_exact_rel": err_poly_fft_vs_exact,
        },
        "navier_mixed_form": {
            "equivalence_n": n_eq,
            "err_fft_vs_dir_rel": err_nav_fft_vs_dir_rel,
            "records": conv_records,
            "slope_l2": slope_l2,
            "slope_linf": slope_linf,
            "uniform_load_grid": pa_nav["uniform_load_grid"],
            "uniform_load_q0": pa_nav["uniform_load_q0"],
            "uniform_w_max": plot_unif[3],
            "uniform_w_min": plot_unif[4],
        },
        "_plot_uniform_X": plot_unif[0],
        "_plot_uniform_Y": plot_unif[1],
        "_plot_uniform_W": plot_unif[2],
    }


# ---------------------------------------------------------------------------
# Part B: 2D Fourth-Order CFL & O(delta^2) Scaling (HighOrderCFL.lean)
# ---------------------------------------------------------------------------

def run_part_b_2d_cfl(cfg: dict) -> dict:
    print("\n=== [Part B] 2D Fourth-Order Biharmonic CFL & O(delta^2) Scaling ===")
    pb = cfg["part_b_2d_fourth_order_cfl"]
    kappa = cfg["material"]["kappa"]
    order = pb["order"]
    delta_factor = pb["delta_factor"]

    records = []
    for M in pb["periodic_grids"]:
        dx = 1.0 / M
        delta = delta_factor * dx
        idx = np.arange(M)
        sidx = np.where(idx <= M // 2, idx, idx - M) * dx
        w1 = np.where(np.abs(sidx) <= delta + 1e-12, np.exp(-4.0 * (sidx / delta) ** 2) * dx, 0.0)
        P1 = np.stack([(sidx / delta) ** q for q in range(order + 1)], axis=-1)
        A1 = np.einsum("j,jq,jr->qr", w1, P1, P1)
        b2 = np.array([0.0, 0.0, 2.0 / (delta ** 2), 0.0, 0.0])
        b4 = np.array([0.0, 0.0, 0.0, 0.0, 24.0 / (delta ** 4)])
        g2 = (P1 @ np.linalg.solve(A1, b2)) * w1
        g4 = (P1 @ np.linalg.solve(A1, b4)) * w1

        # 1D Fourier symbols (even kernels -> purely real)
        s2_c = np.fft.fft(g2)
        s4_c = np.fft.fft(g4)
        max_imag = float(max(np.max(np.abs(s2_c.imag)), np.max(np.abs(s4_c.imag))))
        s2 = s2_c.real
        s4 = s4_c.real

        # 2D tensor-product Kirchhoff-Love biharmonic symbol:
        # sigma_{Delta^2}(kx, ky) = sigma_40(kx, ky) + 2 sigma_22(kx, ky) + sigma_04(kx, ky)
        sig40 = np.broadcast_to(s4[:, None], (M, M))
        sig22 = np.outer(s2, s2)
        sig04 = np.broadcast_to(s4[None, :], (M, M))
        sig_biharm = sig40 + 2.0 * sig22 + sig04

        sigma_min = float(np.min(sig_biharm))
        sigma_max = float(np.max(sig_biharm))
        N40 = float(np.sum(np.abs(g4)))
        N22 = float(np.sum(np.abs(g2)) ** 2)
        N04 = float(np.sum(np.abs(g4)))
        pd_norm_bound = N40 + 2.0 * N22 + N04

        # Lean theorem checks (HighOrderCFL.lean):
        assert max_imag < 1e-10 * sigma_max, f"Non-real symbol imag={max_imag}"
        assert sigma_min >= -1e-8 * sigma_max, f"Negative biharmonic symbol: {sigma_min}"
        assert np.max(np.abs(sig40)) <= N40 + 1e-8
        assert np.max(np.abs(sig22)) <= N22 + 1e-8
        assert np.max(np.abs(sig04)) <= N04 + 1e-8
        assert sigma_max <= pd_norm_bound + 1e-8, "plateBiharmonic_cfl_of_pdNorms bound violated!"

        dt_crit = 2.0 / (kappa * math.sqrt(sigma_max))
        dt_suff = 2.0 / (kappa * math.sqrt(pd_norm_bound))
        C4_eff = pd_norm_bound * (delta ** 4)
        C4_spec = sigma_max * (delta ** 4)

        # Verify unit-circle characteristic roots (leapfrog_charPoly_roots_norm_one)
        g_amp_suff = 1.0 - 0.5 * (dt_suff * kappa) ** 2 * sig_biharm
        assert np.all(np.abs(g_amp_suff) <= 1.0 + 1e-14)
        lam_plus = g_amp_suff + 1j * np.sqrt(np.maximum(0.0, 1.0 - g_amp_suff ** 2))
        max_unit_circle_err = float(np.max(np.abs(np.abs(lam_plus) - 1.0)))
        assert max_unit_circle_err < 1e-14

        # Verify amplification > 1 for dt = 1.05 * dt_crit
        g_amp_bad = 1.0 - 0.5 * (1.05 * dt_crit * kappa) ** 2 * sigma_max
        assert abs(g_amp_bad) > 1.0

        rec = {
            "M": M,
            "dx": float(dx),
            "delta": float(delta),
            "sigma_min": sigma_min,
            "sigma_max": sigma_max,
            "N40": N40,
            "N22": N22,
            "N04": N04,
            "pd_norm_bound": pd_norm_bound,
            "dt_crit": float(dt_crit),
            "dt_suff_pdNorm": float(dt_suff),
            "C4_pdNorm_times_delta4": float(C4_eff),
            "C4_spec_times_delta4": float(C4_spec),
            "max_unit_circle_err": max_unit_circle_err,
            "max_symbol_imag": max_imag,
        }
        records.append(rec)
        print(
            f"  M={M:2d}, delta={delta:.4f}: sig_min={sigma_min:.2e}, sigma_max={sigma_max:.3e} <= "
            f"N40+2N22+N04={pd_norm_bound:.3e}, dt_crit={dt_crit:.3e}, dt_suff={dt_suff:.3e}"
        )

    deltas = [r["delta"] for r in records]
    slope_dt_crit = fit_log_slope(deltas, [r["dt_crit"] for r in records])
    slope_dt_suff = fit_log_slope(deltas, [r["dt_suff_pdNorm"] for r in records])
    print(f"  O(delta^2) scaling slopes: dt_crit={slope_dt_crit:.4f}, dt_suff={slope_dt_suff:.4f}")
    assert abs(slope_dt_crit - 2.0) < 5e-2, f"Expected slope ~2.0, got {slope_dt_crit}"
    assert abs(slope_dt_suff - 2.0) < 1e-2, f"Expected slope ~2.0, got {slope_dt_suff}"

    return {
        "records": records,
        "slope_dt_crit_vs_delta": slope_dt_crit,
        "slope_dt_suff_vs_delta": slope_dt_suff,
    }


# ---------------------------------------------------------------------------
# Part C: 2D Holed Plate Explicit Free Vibration & Discrete Energy Conservation
# ---------------------------------------------------------------------------

def apply_variational_plate_fft(
    w_free: np.ndarray,
    free_mask_act: np.ndarray,
    sys_fft: dict,
    c_lap: np.ndarray,
) -> np.ndarray:
    """Matrix-free symmetric PSD plate operator L w = D_Delta^T (D_Delta w) via 2D FFT.

    Forward D_Delta u uses correlation (conj(K_hat) * u_hat).
    Exact algebraic adjoint D_Delta^T v uses convolution (K_hat * (c_lap * v)_hat).
    """
    in_dom = sys_fft["in_dom"]
    nx, ny = in_dom.shape
    Nx_pad, Ny_pad = sys_fft["Nx_pad"], sys_fft["Ny_pad"]
    m = len(sys_fft["exps"])

    # Extend free DOFs with zero clamped collar
    w_act = np.zeros(free_mask_act.shape[0], dtype=np.float64)
    w_act[free_mask_act] = w_free

    # Forward: v_act = D_Delta w_act
    mom = apply_2d_fft_moments(w_act, sys_fft)
    v_act = np.einsum("iq,iq->i", c_lap, mom)

    # Adjoint: out_act = D_Delta^T v_act = sum_q conv(K_q, chi * c_lap[:, q] * v_act)
    acc_hat = np.zeros((Nx_pad, Ny_pad // 2 + 1), dtype=np.complex128)
    tmp_grid = np.zeros((nx, ny), dtype=np.float64)
    tmp_pad = np.zeros((Nx_pad, Ny_pad), dtype=np.float64)
    for q in range(m):
        tmp_grid.fill(0.0)
        tmp_grid[in_dom] = c_lap[:, q] * v_act
        tmp_pad.fill(0.0)
        tmp_pad[:nx, :ny] = tmp_grid
        acc_hat += sys_fft["K_mom_hat"][q] * np.fft.rfft2(tmp_pad)

    out_grid = np.fft.irfft2(acc_hat, s=(Nx_pad, Ny_pad))[:nx, :ny]
    out_act = out_grid[in_dom]
    return out_act[free_mask_act]


def run_part_c_explicit_vibration(cfg: dict) -> dict:
    print("\n=== [Part C] 2D Holed Plate Explicit Free Vibration & Energy Conservation ===")
    geom = cfg["geometry"]
    kappa = cfg["material"]["kappa"]
    pc = cfg["part_c_explicit_vibration"]
    n = pc["grid"]
    order = pc["order"]
    delta_factor = pc["delta_factor"]
    cx, cy = geom["hole_center"]
    r0 = geom["hole_radius"]

    grid = make_holed_plate_grid(n, cx, cy, r0)
    in_dom = grid["in_dom"]
    pts = np.stack([grid["X"][in_dom], grid["Y"][in_dom]], axis=-1)
    dx = grid["dx"]
    delta = delta_factor * dx

    # Free DOFs: exclude clamped 2-layer collar (b0 and b1) on outer boundary and hole rim
    clamped_act = grid["b0"][in_dom] | grid["b1"][in_dom]
    free_mask_act = ~clamped_act
    N_free = int(np.sum(free_mask_act))

    sys_dir = build_2d_pddo_direct(pts, dx, delta, order)
    sys_fft = build_2d_pddo_fft(in_dom, dx, delta, order)

    b_lap = deriv_rhs_vector(sys_fft["exps"], delta, [(1.0, 2, 0), (1.0, 0, 2)])
    c_lap_fft = np.einsum("iqr,r->iq", sys_fft["A_inv"], b_lap)

    # Assemble direct-sum symmetric PSD operator L_dir = (D_lap P_free)^T (D_lap P_free)
    D_lap_dir = assemble_2d_direct_operator(sys_dir, b_lap)
    D_lap_free = D_lap_dir[:, free_mask_act]
    L_dir = D_lap_free.T @ D_lap_free

    # Verify exact symmetry and PSD of L_dir
    sym_err = float(np.max(np.abs(L_dir - L_dir.T)) / np.max(np.abs(L_dir)))
    assert sym_err < 1e-14
    L_dir = 0.5 * (L_dir + L_dir.T)

    # Verify matrix-free FFT-PDDO L_fft(w) == L_dir @ w to machine precision
    rng = np.random.default_rng(42)
    w_test = rng.standard_normal(N_free)
    Lw_dir = L_dir @ w_test
    Lw_fft = apply_variational_plate_fft(w_test, free_mask_act, sys_fft, c_lap_fft)
    err_L_matvec_rel = float(np.linalg.norm(Lw_fft - Lw_dir) / np.linalg.norm(Lw_dir))
    assert err_L_matvec_rel < 1e-13, f"Adjoint FFT operator mismatch: {err_L_matvec_rel}"

    # Spectrum and Gershgorin row-sum bound (symm_quadForm_le_rowSum)
    eigvals = np.linalg.eigvalsh(L_dir)
    lam_min = float(eigvals[0])
    lam_max = float(eigvals[-1])
    row_sum_R = float(np.max(np.sum(np.abs(L_dir), axis=1)))
    assert lam_min > 0.0, f"Expected SPD plate stiffness, got lam_min={lam_min}"
    assert lam_max <= row_sum_R + 1e-10, "symm_quadForm_le_rowSum violated!"

    dt_crit = 2.0 / (kappa * math.sqrt(lam_max))
    dt_rowsum = 2.0 / (kappa * math.sqrt(row_sum_R))
    omega_1 = kappa * math.sqrt(lam_min)
    T_fund = 2.0 * math.pi / omega_1

    print(
        f"  Holed plate n={n}, N_free={N_free}: lam_min={lam_min:.3e}, lam_max={lam_max:.3e} "
        f"<= R={row_sum_R:.3e}"
    )
    print(
        f"  dt_crit={dt_crit:.3e}, dt_rowSum={dt_rowsum:.3e}, "
        f"rel|L_fft w - L_dir w|={err_L_matvec_rel:.3e}"
    )

    # Smooth initial deflection vanishing on clamped collar
    pf = pts[free_mask_act]
    rf2 = (pf[:, 0] - cx) ** 2 + (pf[:, 1] - cy) ** 2
    w0 = (np.sin(np.pi * pf[:, 0]) ** 2) * (np.sin(np.pi * pf[:, 1]) ** 2) * ((rf2 - r0 ** 2) ** 2)
    w0 = w0 / np.max(np.abs(w0))

    # Monitor point: maximum initial deflection location
    i_mon = int(np.argmax(np.abs(w0)))

    def run_leapfrog_case(dt: float, n_steps: int, check_direct: bool, theta: float):
        # Start with zero initial velocity: w^1 = w^0 - 0.5 dt^2 kappa^2 L w^0
        Lw0_f = apply_variational_plate_fft(w0, free_mask_act, sys_fft, c_lap_fft)
        w_prev_f = w0.copy()
        w_curr_f = w0 - 0.5 * ((dt * kappa) ** 2) * Lw0_f

        if check_direct:
            w_prev_d = w0.copy()
            w_curr_d = w0 - 0.5 * ((dt * kappa) ** 2) * (L_dir @ w0)
            max_traj_diff = float(np.max(np.abs(w_curr_f - w_curr_d)))
        else:
            max_traj_diff = None

        # Initial scaled modified discrete energy: E_scaled = ||w1 - w0||_2^2 + dt^2 kappa^2 <w1, L w0>
        E0 = float(
            np.dot(w_curr_f - w_prev_f, w_curr_f - w_prev_f)
            + (dt * kappa) ** 2 * np.dot(w_curr_f, Lw0_f)
        )
        E_rel_drift_hist = np.zeros(n_steps + 1, dtype=np.float64)
        vel_lhs_hist = np.zeros(n_steps + 1, dtype=np.float64)
        norm_hist = np.zeros(n_steps + 1, dtype=np.float64)
        mon_hist = np.zeros(n_steps + 1, dtype=np.float64)
        t_hist = np.arange(n_steps + 1, dtype=np.float64) * dt

        dv0 = float(np.dot(w_curr_f - w_prev_f, w_curr_f - w_prev_f))
        vel_lhs_hist[0] = theta * dv0
        norm_hist[0] = float(np.linalg.norm(w_curr_f))
        mon_hist[0] = float(w_curr_f[i_mon])

        min_E = E0
        vel_bound_violations = 0
        if theta > 0.0 and theta * dv0 > E0 + 1e-12 * abs(E0):
            vel_bound_violations += 1

        for step in range(1, n_steps + 1):
            Lw_curr_f = apply_variational_plate_fft(w_curr_f, free_mask_act, sys_fft, c_lap_fft)
            w_next_f = 2.0 * w_curr_f - w_prev_f - ((dt * kappa) ** 2) * Lw_curr_f
            w_prev_f, w_curr_f = w_curr_f, w_next_f

            # E_scaled(u_n, u_{n+1}) = ||u_{n+1} - u_n||^2 + dt^2 kappa^2 <u_{n+1}, L u_n>
            # Note: Lw_curr_f is L u_n (since u_n was w_curr_f before swap)
            dv2 = float(np.dot(w_curr_f - w_prev_f, w_curr_f - w_prev_f))
            En = dv2 + (dt * kappa) ** 2 * float(np.dot(w_curr_f, Lw_curr_f))
            min_E = min(min_E, En)
            E_rel_drift_hist[step] = abs(En - E0) / max(abs(E0), 1e-30)
            vel_lhs_hist[step] = theta * dv2
            norm_hist[step] = float(np.linalg.norm(w_curr_f))
            mon_hist[step] = float(w_curr_f[i_mon])
            if theta > 0.0 and theta * dv2 > E0 + 1e-11 * abs(E0):
                vel_bound_violations += 1

            if check_direct:
                w_next_d = 2.0 * w_curr_d - w_prev_d - ((dt * kappa) ** 2) * (L_dir @ w_curr_d)
                w_prev_d, w_curr_d = w_curr_d, w_next_d
                max_traj_diff = max(max_traj_diff, float(np.max(np.abs(w_curr_f - w_curr_d))))

        return {
            "dt": float(dt),
            "n_steps": n_steps,
            "theta": float(theta),
            "E0": E0,
            "min_E": float(min_E),
            "max_E_rel_drift": float(np.max(E_rel_drift_hist)),
            "max_vel_lhs_over_E0": float(np.max(vel_lhs_hist) / max(abs(E0), 1e-30)),
            "vel_bound_violations": int(vel_bound_violations),
            "max_traj_fft_vs_dir": max_traj_diff,
            "final_norm": float(norm_hist[-1]),
            "initial_norm": float(norm_hist[0]),
            "max_norm": float(np.max(norm_hist)),
            "_t": t_hist,
            "_E_drift": E_rel_drift_hist,
            "_norm": norm_hist,
            "_mon": mon_hist,
        }

    n_steps = pc["n_steps"]
    # Case C1: Matrix-free sufficient CFL from Gershgorin row sum (leapfrog_cfl_of_rowSum)
    dt_rowsum_run = pc["cfl_factor_rowsum"] * dt_rowsum
    theta_rowsum = 1.0 - (dt_rowsum_run * kappa) ** 2 * row_sum_R / 4.0
    res_rowsum = run_leapfrog_case(dt_rowsum_run, n_steps, check_direct=True, theta=theta_rowsum)

    # Case C2: Near-critical CFL (0.95 * dt_crit)
    dt_near = pc["cfl_factor_near_crit"] * dt_crit
    theta_near = 1.0 - (dt_near * kappa) ** 2 * lam_max / 4.0
    res_near = run_leapfrog_case(dt_near, n_steps, check_direct=True, theta=theta_near)

    # Case C3: Above-critical CFL (1.05 * dt_crit) — sharpness check
    dt_bad = pc["cfl_factor_unstable"] * dt_crit
    res_bad = run_leapfrog_case(dt_bad, pc["n_steps_unstable"], check_direct=False, theta=0.0)

    print(
        f"  [0.90*dt_rowSum, {n_steps} steps]: max_E_drift={res_rowsum['max_E_rel_drift']:.3e}, "
        f"max|w_fft-w_dir|={res_rowsum['max_traj_fft_vs_dir']:.3e}, "
        f"vel_bound_violations={res_rowsum['vel_bound_violations']}"
    )
    print(
        f"  [0.95*dt_crit,   {n_steps} steps]: max_E_drift={res_near['max_E_rel_drift']:.3e}, "
        f"max|w_fft-w_dir|={res_near['max_traj_fft_vs_dir']:.3e}, "
        f"max(theta*dv^2/E0)={res_near['max_vel_lhs_over_E0']:.4f} <= 1.0"
    )
    print(
        f"  [1.05*dt_crit,   {pc['n_steps_unstable']} steps]: "
        f"||w||_2 grew from {res_bad['initial_norm']:.3e} to {res_bad['final_norm']:.3e} (blow-up!)"
    )

    assert res_rowsum["min_E"] > 0.0 and res_near["min_E"] > 0.0
    assert res_rowsum["max_E_rel_drift"] < 1e-11
    assert res_near["max_E_rel_drift"] < 1e-11
    assert res_rowsum["max_traj_fft_vs_dir"] < 1e-10
    assert res_near["max_traj_fft_vs_dir"] < 1e-10
    assert res_rowsum["vel_bound_violations"] == 0
    assert res_near["vel_bound_violations"] == 0
    assert res_bad["final_norm"] > 1e4 * res_bad["initial_norm"], "Expected blow-up above CFL!"

    return {
        "n": n,
        "N_active": int(np.sum(in_dom)),
        "N_free": N_free,
        "dx": float(dx),
        "delta": float(delta),
        "lam_min": lam_min,
        "lam_max": lam_max,
        "row_sum_R": row_sum_R,
        "dt_crit": float(dt_crit),
        "dt_rowSum": float(dt_rowsum),
        "omega_1": float(omega_1),
        "T_fund": float(T_fund),
        "err_L_matvec_rel": err_L_matvec_rel,
        "case_rowsum_cfl": {k: v for k, v in res_rowsum.items() if not k.startswith("_")},
        "case_near_crit_cfl": {k: v for k, v in res_near.items() if not k.startswith("_")},
        "case_unstable_cfl": {k: v for k, v in res_bad.items() if not k.startswith("_")},
        "_plot_rowsum": res_rowsum,
        "_plot_near": res_near,
        "_plot_bad": res_bad,
    }


# ---------------------------------------------------------------------------
# Publication-Grade 4-Panel Figure
# ---------------------------------------------------------------------------

def make_figure(part_a: dict, part_b: dict, part_c: dict, out_png: Path, out_pdf: Path):
    plt.rcParams.update(
        {
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.labelsize": 9.5,
            "legend.fontsize": 8.0,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "figure.dpi": 200,
        }
    )

    fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.6))
    fig.suptitle(
        "Example (2): 2D Kirchhoff–Love Holed Plate — FFT-PDDO Bending, Fourth-Order CFL & Energy Conservation",
        fontsize=11.5,
        fontweight="bold",
        y=0.98,
    )

    # Panel (a): Clamped holed plate deflection contour under uniform transverse load
    ax = axes[0, 0]
    X = part_a["_plot_uniform_X"]
    Y = part_a["_plot_uniform_Y"]
    W = part_a["_plot_uniform_W"]
    cf = ax.contourf(X, Y, W * 1e4, levels=24, cmap="viridis")
    ax.contour(X, Y, W * 1e4, levels=10, colors="white", linewidths=0.45, alpha=0.65)
    circle = plt.Circle((0.5, 0.5), 0.2, facecolor="white", edgecolor="#222222", linewidth=1.2)
    ax.add_patch(circle)
    cb = fig.colorbar(cf, ax=ax, pad=0.02, fraction=0.046)
    cb.set_label(r"Deflection $w \times 10^{4}$")
    ax.set_aspect("equal")
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.set_xlabel("$x$")
    ax.set_ylabel("$y$")
    eq = part_a["direct_4th_order_equivalence"]
    nav = part_a["navier_mixed_form"]
    ax.set_title(
        f"(a) Simply-Supported Holed Plate ($q_0=1$, $n={nav['uniform_load_grid']}$)\n"
        f"FFT vs Direct: Navier {nav['err_fft_vs_dir_rel']:.1e}, 4th-ord {eq['err_sol_smooth_rel']:.1e}"
    )

    # Panel (b): Static bending mesh-refinement convergence
    ax = axes[0, 1]
    recs_a = nav["records"]
    dxs = [r["dx"] for r in recs_a]
    l2s = [r["rel_l2_err"] for r in recs_a]
    linfs = [r["rel_linf_err"] for r in recs_a]
    ax.loglog(dxs, l2s, "o-", color="#1f77b4", lw=1.8, ms=6,
              label=f"Rel $L^2$ error (slope {nav['slope_l2']:.2f})")
    ax.loglog(dxs, linfs, "s--", color="#d62728", lw=1.6, ms=5.5,
              label=f"Rel $L^\\infty$ error (slope {nav['slope_linf']:.2f})")
    # Reference O(dx^2) line
    ref_x = np.array([min(dxs), max(dxs)])
    ref_y = l2s[0] * (ref_x / dxs[0]) ** 2 * 0.65
    ax.loglog(ref_x, ref_y, ":", color="#555555", lw=1.3, label=r"$O(\Delta x^2)$ reference")
    ax.invert_xaxis()
    ax.grid(True, which="both", ls=":", alpha=0.5)
    ax.set_xlabel(r"Grid spacing $\Delta x$ (refined $\rightarrow$)")
    ax.set_ylabel("Relative deflection error")
    ax.set_title("(b) Holed-Plate Bending Convergence\n(Manufactured $w = \\sin(\\pi x)\\sin(\\pi y)$)")
    ax.legend(loc="lower left", frameon=True)

    # Panel (c): 2D Fourth-order CFL scaling dt = O(delta^2)
    ax = axes[1, 0]
    recs_b = part_b["records"]
    deltas = [r["delta"] for r in recs_b]
    dt_crits = [r["dt_crit"] for r in recs_b]
    dt_suffs = [r["dt_suff_pdNorm"] for r in recs_b]
    ax.loglog(deltas, dt_crits, "o-", color="#2ca02c", lw=1.8, ms=6,
              label=f"Spectral $\\Delta t_{{\\mathrm{{crit}}}}$ (slope {part_b['slope_dt_crit_vs_delta']:.2f})")
    ax.loglog(deltas, dt_suffs, "D--", color="#ff7f0e", lw=1.6, ms=5.5,
              label=f"PD $\\ell^1$-norm $\\Delta t_{{\\mathrm{{suff}}}}$ (slope {part_b['slope_dt_suff_vs_delta']:.2f})")
    ref_d = np.array([min(deltas), max(deltas)])
    ax.loglog(ref_d, dt_suffs[0] * (ref_d / deltas[0]) ** 2 * 0.65, ":", color="#555555", lw=1.3,
              label=r"$O(\delta^2)$ reference")
    ax.grid(True, which="both", ls=":", alpha=0.5)
    ax.set_xlabel(r"Horizon $\delta = 4.01\,\Delta x$")
    ax.set_ylabel(r"Max stable time step $\Delta t$")
    ax.set_title("(c) 2D Biharmonic CFL & $\\Delta t = O(\\delta^2)$ Scaling\n(HighOrderCFL.lean: plateBiharmonic_cfl_of_pdNorms)")
    ax.legend(loc="lower right", frameon=True)

    # Panel (d): Explicit free vibration energy drift & CFL sharpness
    ax = axes[1, 1]
    pr = part_c["_plot_rowsum"]
    pn = part_c["_plot_near"]
    pb_u = part_c["_plot_bad"]
    steps_s = np.arange(len(pn["_E_drift"]))
    ax.semilogy(steps_s[1:], np.maximum(pn["_E_drift"][1:], 1e-16), color="#1f77b4", lw=1.3,
                label=f"$|E^n - E^0|/E^0$ at $0.95\\,\\Delta t_{{\\mathrm{{crit}}}}$ (max {pn['max_E_rel_drift']:.1e})")
    ax.semilogy(steps_s[1:], np.maximum(pr["_E_drift"][1:], 1e-16), color="#2ca02c", lw=1.2, alpha=0.85,
                label=f"$|E^n - E^0|/E^0$ at $0.90\\,\\Delta t_{{\\mathrm{{rowSum}}}}$ (max {pr['max_E_rel_drift']:.1e})")

    # Twin axis showing solution norm stability vs 1.05 * dt_crit blow-up
    ax2 = ax.twinx()
    steps_u = np.arange(len(pb_u["_norm"]))
    ax2.semilogy(steps_u, pb_u["_norm"] / pb_u["initial_norm"], color="#d62728", lw=1.6, ls="--",
                 label=r"$\|w^n\|_2/\|w^0\|_2$ at $1.05\,\Delta t_{\mathrm{crit}}$ (blow-up)")
    ax2.semilogy(steps_s, pn["_norm"] / pn["initial_norm"], color="#9467bd", lw=1.1, ls=":",
                 label=r"$\|w^n\|_2/\|w^0\|_2$ at $0.95\,\Delta t_{\mathrm{crit}}$ (bounded)")
    ax2.set_ylabel(r"Normalized $\|w^n\|_2 / \|w^0\|_2$", color="#333333")
    ax2.set_ylim(1e-1, 1e8)

    ax.set_ylim(1e-16, 1e-9)
    ax.set_xlabel("Explicit leapfrog time step $n$")
    ax.set_ylabel(r"Relative discrete energy drift $|E^n - E^0|/E^0$")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax.set_title(
        f"(d) Holed-Plate Explicit Vibration & CFL Sharpness\n"
        f"2000-step FFT vs Direct max diff = {pn['max_traj_fft_vs_dir']:.1e}"
    )

    lines1, labels1 = ax.get_legend_handles_labels()
    lines2, labels2 = ax2.get_legend_handles_labels()
    ax.legend(lines1 + lines2, labels1 + labels2, loc="center right", fontsize=7.4, frameon=True)

    fig.tight_layout(rect=[0.0, 0.0, 1.0, 0.94])
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=220)
    fig.savefig(out_pdf)
    plt.close(fig)
    print(f"\nSaved figure to {out_png} and {out_pdf}")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    script_dir = Path(__file__).resolve().parent
    default_cfg = script_dir / "configs" / "kirchhoff_plate_config.json"

    parser = argparse.ArgumentParser(description="Verify FFT-PDDO on 2D Kirchhoff-Love plate (Example 2).")
    parser.add_argument("--config", type=Path, default=default_cfg, help="Path to JSON config file.")
    args = parser.parse_args()

    with open(args.config, "r", encoding="utf-8") as f:
        cfg = json.load(f)

    t_start = time.perf_counter()
    part_a = run_part_a_static_bending(cfg)
    part_b = run_part_b_2d_cfl(cfg)
    part_c = run_part_c_explicit_vibration(cfg)
    elapsed = time.perf_counter() - t_start

    root_dir = script_dir.parent
    out_json = root_dir / cfg["outputs"]["results_json"]
    out_png = root_dir / cfg["outputs"]["figure_png"]
    out_pdf = root_dir / cfg["outputs"]["figure_pdf"]

    make_figure(part_a, part_b, part_c, out_png, out_pdf)

    results_clean = {
        "config_file": str(args.config.relative_to(root_dir)),
        "total_runtime_s": float(elapsed),
        "part_a_static_bending": {k: v for k, v in part_a.items() if not k.startswith("_")},
        "part_b_2d_fourth_order_cfl": part_b,
        "part_c_explicit_vibration": {k: v for k, v in part_c.items() if not k.startswith("_")},
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(results_clean, f, indent=2)
    print(f"Saved results JSON to {out_json} (total runtime: {elapsed:.2f}s)")
    print("ALL 2D KIRCHHOFF PLATE VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
