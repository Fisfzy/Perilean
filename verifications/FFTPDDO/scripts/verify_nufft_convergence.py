#!/usr/bin/env python3
"""Numerical verification of NUFFT-PDDO convergence on 1D and 2D nonuniform point clouds.

Validates the formally verified theorems in PeriLean/FFTPDDO/NUFFT.lean:
  1. nufftCorr_eq_effectiveKernel & nufftCorr_fft_eq (zero-padded FFT grid correlation)
  2. nufft_pddo_error_bound: O(h_S + h_T) first-order convergence under LocalPartitionOfUnity
     (Nearest Grid Point transfer)
  3. nufft_pddo_quadratic_error_bound: O((h_S + h_T)^2) second-order convergence under
     LinearReproducingTransfer (piecewise-linear / bilinear hat transfer)
  4. nufft_pddo_exact_of_zero_radius: machine-precision equivalence when h_S = h_T = 0
  5. perturbed_pddo_error_bound: |D^b f - D~^b f| <= ||a_i||_1 (eps_m + eps_A ||c~_i||_1)
  6. nufft_shapeMatrix_coercive: lambda_min(A~_i) >= lambda_min(A_i) - m * eps_A
  7. End-to-end PDE equivalence: 1D mixed-BC BVP and 2D L-shaped Poisson BVP solved on
     perturbed/nonuniform point clouds converge to direct-sum PDDO PDE solutions at the
     same O(h_S + h_T) and O((h_S + h_T)^2) rates.
  8. Kernel regularity diagnostic: contrasts C^2-smooth compactly supported Gaussian-tapered
     weight against hard-cutoff Gaussian to illustrate the necessity of the Lipschitz/C^2
     hypotheses (hLip / hquad) in NUFFT.lean.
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
from scipy.sparse.linalg import LinearOperator, gmres


# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------

def next_pow2(k: int) -> int:
    p = 1
    while p < k:
        p *= 2
    return p


def weight_kernel(r_norm: np.ndarray, delta: float, kind: str = "c2_cubic_bump") -> np.ndarray:
    """Evaluate radial PDDO weight omega(xi) with compact support ||xi|| <= delta."""
    s2 = (r_norm / delta) ** 2
    if kind == "c2_cubic_bump":
        inside = s2 < 1.0
        out = np.zeros_like(r_norm, dtype=np.float64)
        out[inside] = (1.0 - s2[inside]) ** 3
        return out
    elif kind == "c2_tapered_gaussian":
        inside = s2 < 1.0
        out = np.zeros_like(r_norm, dtype=np.float64)
        s2_in = s2[inside]
        out[inside] = ((1.0 - s2_in) ** 3) * np.exp(-4.0 * s2_in)
        return out
    elif kind == "hard_cutoff_gaussian":
        inside = r_norm <= delta + 1e-12
        out = np.zeros_like(r_norm, dtype=np.float64)
        out[inside] = np.exp(-4.0 * s2[inside])
        return out
    else:
        raise ValueError(f"Unknown kernel kind: {kind}")


def fit_log_slope(h_vals, err_vals) -> float:
    """Least-squares log-log slope of err vs h."""
    log_h = np.log(np.asarray(h_vals, dtype=np.float64))
    log_e = np.log(np.asarray(err_vals, dtype=np.float64))
    slope, _ = np.polyfit(log_h, log_e, 1)
    return float(slope)


# ---------------------------------------------------------------------------
# 1D Nonuniform Point Cloud: Direct PDDO & NUFFT-PDDO
# ---------------------------------------------------------------------------

def make_1d_point_cloud(N: int, alpha: float, seed: int):
    """Generate 1D perturbed nonuniform point cloud on [0, 1] with Voronoi volumes."""
    x_unif = np.linspace(0.0, 1.0, N)
    dx = x_unif[1] - x_unif[0]
    rng = np.random.default_rng(seed)
    x = x_unif.copy()
    if alpha > 0.0:
        eta = rng.uniform(-1.0, 1.0, size=N - 2)
        x[1:-1] = x_unif[1:-1] + alpha * dx * eta
    assert np.all(np.diff(x) > 0.0), "1D perturbed points must remain strictly ordered"

    # Voronoi cell lengths
    vol = np.empty(N, dtype=np.float64)
    vol[0] = 0.5 * (x[1] - x[0])
    vol[-1] = 0.5 * (x[-1] - x[-2])
    vol[1:-1] = 0.5 * (x[2:] - x[:-2])
    assert np.all(vol > 0.0)
    return x, vol, dx


def build_1d_direct_nonuniform(x: np.ndarray, vol: np.ndarray, delta: float, order: int,
                               kernel_kind: str = "c2_cubic_bump"):
    """Direct-sum 1D PDDO on arbitrary nonuniform point cloud."""
    N = len(x)
    m = order + 1
    xi = x[None, :] - x[:, None]  # xi[i, j] = x_j - x_i
    w = weight_kernel(np.abs(xi), delta, kernel_kind) * vol[None, :]
    P = np.stack([(xi / delta) ** q for q in range(m)], axis=-1)  # (N, N, m)
    A = np.einsum("ij,ijq,ijr->iqr", w, P, P)
    A_inv = np.linalg.inv(A)
    return A, A_inv, w, P


def apply_1d_direct_nonuniform(u: np.ndarray, A_inv: np.ndarray, w: np.ndarray,
                               P: np.ndarray, delta: float, deriv_order: int):
    m = A_inv.shape[1]
    b = np.zeros(m)
    b[deriv_order] = math.factorial(deriv_order) / (delta ** deriv_order)
    mom = np.einsum("j,ij,ijq->iq", u, w, P)
    return np.einsum("q,iqr,ir->i", b, A_inv, mom), mom


def build_1d_transfer(x: np.ndarray, N_g: int, h_g: float, scheme: str):
    """Build 1D NUFFT transfer indices & weights (same for spreading S and interp T).

    Returns:
        idx: (N, K) integer grid indices
        wts: (N, K) nonnegative partition-of-unity weights
        h_rad: max_i max_{y: W_i(y)>0} |x_i - g_y|
        lin_err: max_i |sum_y W_i(y) g_y - x_i|
    """
    N = len(x)
    if scheme == "ngp":
        k = np.rint(x / h_g).astype(np.int64)
        k = np.clip(k, 0, N_g - 1)
        idx = k[:, None]
        wts = np.ones((N, 1), dtype=np.float64)
    elif scheme == "linear":
        k = np.floor(x / h_g).astype(np.int64)
        k = np.clip(k, 0, N_g - 2)
        t = (x - k * h_g) / h_g
        t = np.clip(t, 0.0, 1.0)
        idx = np.stack([k, k + 1], axis=-1)
        wts = np.stack([1.0 - t, t], axis=-1)
    else:
        raise ValueError(f"Unknown 1D transfer scheme: {scheme}")

    # Verify LocalPartitionOfUnity
    assert np.all(wts >= -1e-15)
    assert np.max(np.abs(np.sum(wts, axis=1) - 1.0)) < 1e-14

    g_pos = idx * h_g
    active = wts > 0.0
    h_rad = float(np.max(np.abs(x[:, None] - g_pos)[active]))
    lin_err = float(np.max(np.abs(np.sum(wts * g_pos, axis=1) - x)))
    if scheme == "linear":
        assert lin_err < 1e-14, f"Linear reproduction failed: {lin_err}"
    return idx, wts, h_rad, lin_err


def spread_1d(vals: np.ndarray, idx: np.ndarray, wts: np.ndarray, N_pad: int) -> np.ndarray:
    rho = np.zeros(N_pad, dtype=np.float64)
    for c in range(idx.shape[1]):
        np.add.at(rho, idx[:, c], wts[:, c] * vals)
    return rho


def interp_1d(grid_field: np.ndarray, idx: np.ndarray, wts: np.ndarray) -> np.ndarray:
    return np.sum(wts * grid_field[idx], axis=1)


def build_1d_nufft(x: np.ndarray, vol: np.ndarray, delta: float, order: int,
                   oversample: int, dx_base: float, scheme: str,
                   kernel_kind: str = "c2_cubic_bump"):
    """Build 1D NUFFT-PDDO shape matrices A~_i and precomputed FFT kernels."""
    N = len(x)
    m = order + 1
    h_g = dx_base / oversample
    N_g = int(round(1.0 / h_g)) + 1
    M_half = int(math.ceil(delta / h_g)) + 2
    N_pad = next_pow2(N_g + 2 * M_half + 4)

    idx, wts, h_rad, lin_err = build_1d_transfer(x, N_g, h_g, scheme)

    # Precompute Hankel kernels K_s on zero-padded grid
    offsets = np.arange(N_pad)
    signed = np.where(offsets <= N_pad // 2, offsets, offsets - N_pad)
    xi_g = signed * h_g
    w_g = weight_kernel(np.abs(xi_g), delta, kernel_kind)

    K_hat_conj = {}
    for s in range(2 * m - 1):
        K_s = ((xi_g / delta) ** s) * w_g
        K_hat_conj[s] = np.conj(np.fft.rfft(K_s))

    # Spread volume field rho_1 = spread(V)
    rho_1 = spread_1d(vol, idx, wts, N_pad)
    rho_1_hat = np.fft.rfft(rho_1)

    hankel = [
        interp_1d(np.fft.irfft(K_hat_conj[s] * rho_1_hat, n=N_pad), idx, wts)
        for s in range(2 * m - 1)
    ]
    A_til = np.zeros((N, m, m), dtype=np.float64)
    for q in range(m):
        for r in range(m):
            A_til[:, q, r] = hankel[q + r]
    A_til_inv = np.linalg.inv(A_til)
    return {
        "A_til": A_til,
        "A_til_inv": A_til_inv,
        "K_hat_conj": K_hat_conj,
        "idx": idx,
        "wts": wts,
        "N_pad": N_pad,
        "N_g": N_g,
        "h_g": h_g,
        "h_S": h_rad,
        "h_T": h_rad,
        "lin_err": lin_err,
        "vol": vol,
    }


def apply_1d_nufft(u: np.ndarray, ctx: dict, delta: float, deriv_order: int):
    """Apply 1D NUFFT-PDDO derivative operator."""
    A_til_inv = ctx["A_til_inv"]
    m = A_til_inv.shape[1]
    b = np.zeros(m)
    b[deriv_order] = math.factorial(deriv_order) / (delta ** deriv_order)

    rho_f = spread_1d(ctx["vol"] * u, ctx["idx"], ctx["wts"], ctx["N_pad"])
    rho_f_hat = np.fft.rfft(rho_f)

    mom_til = np.zeros((len(u), m), dtype=np.float64)
    for q in range(m):
        corr_q = np.fft.irfft(ctx["K_hat_conj"][q] * rho_f_hat, n=ctx["N_pad"])
        mom_til[:, q] = interp_1d(corr_q, ctx["idx"], ctx["wts"])

    c_til = np.einsum("iqr,ir->iq", A_til_inv, mom_til)
    deriv = c_til @ b
    return deriv, mom_til, c_til


def solve_1d_bvp_matrix(x: np.ndarray, apply_D1, apply_D2):
    """Assemble and solve 1D BVP: -u'' + 2u = (pi^2+2)sin(pi x), u(0)=0, u'(1)=-pi."""
    N = len(x)
    M = np.zeros((N, N), dtype=np.float64)
    e = np.zeros(N, dtype=np.float64)
    for j in range(N):
        e[j] = 1.0
        d1 = apply_D1(e)
        d2 = apply_D2(e)
        col = -d2 + 2.0 * e
        col[0] = e[0]
        col[-1] = d1[-1]
        M[:, j] = col
        e[j] = 0.0
    rhs = (math.pi ** 2 + 2.0) * np.sin(math.pi * x)
    rhs[0] = 0.0
    rhs[-1] = math.pi * math.cos(math.pi)
    return np.linalg.solve(M, rhs)


# ---------------------------------------------------------------------------
# 2D Nonuniform Point Cloud on L-Shaped Domain: Direct PDDO & NUFFT-PDDO
# ---------------------------------------------------------------------------

def make_2d_lshape_point_cloud(n_grid: int, alpha: float, seed: int):
    """Generate 2D perturbed nonuniform point cloud on L-shaped domain [0,1]^2 \\ (0.5,1]^2."""
    xs = np.linspace(0.0, 1.0, n_grid)
    ys = np.linspace(0.0, 1.0, n_grid)
    dx = xs[1] - xs[0]
    XX, YY = np.meshgrid(xs, ys, indexing="ij")
    in_domain = (XX <= 0.5 + 1e-12) | (YY <= 0.5 + 1e-12)

    # Identify boundary vs interior nodes on the base L-shaped grid
    pts_list = []
    bdy_flags = []
    rng = np.random.default_rng(seed)

    def is_corner(xv, yv):
        corners = [(0.0, 0.0), (1.0, 0.0), (1.0, 0.5), (0.5, 0.5), (0.5, 1.0), (0.0, 1.0)]
        return any(abs(xv - cx) < 1e-12 and abs(yv - cy) < 1e-12 for cx, cy in corners)

    for ix in range(n_grid):
        for iy in range(n_grid):
            if not in_domain[ix, iy]:
                continue
            xv, yv = xs[ix], ys[iy]
            on_outer = (abs(xv) < 1e-12 or abs(yv) < 1e-12 or
                        abs(xv - 1.0) < 1e-12 or abs(yv - 1.0) < 1e-12)
            on_cutout = ((abs(xv - 0.5) < 1e-12 and yv >= 0.5 - 1e-12) or
                         (abs(yv - 0.5) < 1e-12 and xv >= 0.5 - 1e-12))
            is_bdy = on_outer or on_cutout
            if alpha > 0.0:
                if not is_bdy:
                    xv = xv + alpha * dx * rng.uniform(-1.0, 1.0)
                    yv = yv + alpha * dx * rng.uniform(-1.0, 1.0)
                elif not is_corner(xv, yv):
                    # Perturb non-corner boundary points tangentially along the boundary edge
                    if abs(xv) < 1e-12 or abs(xv - 1.0) < 1e-12 or (abs(xv - 0.5) < 1e-12 and yv > 0.5):
                        yv = yv + alpha * dx * rng.uniform(-1.0, 1.0)
                    else:
                        xv = xv + alpha * dx * rng.uniform(-1.0, 1.0)
            pts_list.append((xv, yv))
            bdy_flags.append(is_bdy)

    pts = np.asarray(pts_list, dtype=np.float64)
    is_bdy = np.asarray(bdy_flags, dtype=bool)
    # Smooth, strictly positive nonuniform particle volumes
    vol = (dx * dx) * (1.0 + 0.15 * np.sin(2.0 * math.pi * pts[:, 0]) * np.cos(2.0 * math.pi * pts[:, 1]))
    assert np.all(vol > 0.0)
    return pts, is_bdy, vol, dx


MONOMIALS_2D_Q2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def build_2d_direct_nonuniform(pts: np.ndarray, vol: np.ndarray, delta: float,
                               kernel_kind: str = "c2_cubic_bump"):
    """Direct-sum 2D quadratic (m=6) PDDO on arbitrary nonuniform point cloud."""
    diff = pts[None, :, :] - pts[:, None, :]  # (N, N, 2): x_j - x_i
    r = np.linalg.norm(diff, axis=-1)
    w = weight_kernel(r, delta, kernel_kind) * vol[None, :]
    sx = diff[:, :, 0] / delta
    sy = diff[:, :, 1] / delta
    P = np.stack([(sx ** a) * (sy ** b) for a, b in MONOMIALS_2D_Q2], axis=-1)  # (N, N, 6)
    A = np.einsum("ij,ijq,ijr->iqr", w, P, P)
    A_inv = np.linalg.inv(A)
    return A, A_inv, w, P


def apply_2d_direct_laplacian(u: np.ndarray, A_inv: np.ndarray, w: np.ndarray,
                              P: np.ndarray, delta: float):
    b_lap = np.array([0.0, 0.0, 0.0, 2.0 / (delta ** 2), 0.0, 2.0 / (delta ** 2)])
    mom = np.einsum("j,ij,ijq->iq", u, w, P)
    return np.einsum("q,iqr,ir->i", b_lap, A_inv, mom), mom


def build_2d_transfer(pts: np.ndarray, N_g: int, h_g: float, scheme: str):
    """Build 2D NUFFT transfer indices & weights on [0,1]^2 grid of size N_g x N_g."""
    N = pts.shape[0]
    x, y = pts[:, 0], pts[:, 1]
    if scheme == "ngp":
        kx = np.clip(np.rint(x / h_g).astype(np.int64), 0, N_g - 1)
        ky = np.clip(np.rint(y / h_g).astype(np.int64), 0, N_g - 1)
        ix = kx[:, None]
        iy = ky[:, None]
        wts = np.ones((N, 1), dtype=np.float64)
    elif scheme == "bilinear":
        kx = np.clip(np.floor(x / h_g).astype(np.int64), 0, N_g - 2)
        ky = np.clip(np.floor(y / h_g).astype(np.int64), 0, N_g - 2)
        tx = np.clip((x - kx * h_g) / h_g, 0.0, 1.0)
        ty = np.clip((y - ky * h_g) / h_g, 0.0, 1.0)
        ix = np.stack([kx, kx + 1, kx, kx + 1], axis=-1)
        iy = np.stack([ky, ky, ky + 1, ky + 1], axis=-1)
        wts = np.stack([
            (1.0 - tx) * (1.0 - ty),
            tx * (1.0 - ty),
            (1.0 - tx) * ty,
            tx * ty,
        ], axis=-1)
    else:
        raise ValueError(f"Unknown 2D transfer scheme: {scheme}")

    assert np.all(wts >= -1e-15)
    assert np.max(np.abs(np.sum(wts, axis=1) - 1.0)) < 1e-14

    gx = ix * h_g
    gy = iy * h_g
    dist = np.hypot(x[:, None] - gx, y[:, None] - gy)
    active = wts > 0.0
    h_rad = float(np.max(dist[active]))
    lin_err_x = np.max(np.abs(np.sum(wts * gx, axis=1) - x))
    lin_err_y = np.max(np.abs(np.sum(wts * gy, axis=1) - y))
    lin_err = float(max(lin_err_x, lin_err_y))
    if scheme == "bilinear":
        assert lin_err < 1e-14, f"2D bilinear reproduction failed: {lin_err}"
    return ix, iy, wts, h_rad, lin_err


def spread_2d(vals: np.ndarray, ix: np.ndarray, iy: np.ndarray,
              wts: np.ndarray, N_pad: int) -> np.ndarray:
    rho = np.zeros((N_pad, N_pad), dtype=np.float64)
    for c in range(ix.shape[1]):
        np.add.at(rho, (ix[:, c], iy[:, c]), wts[:, c] * vals)
    return rho


def interp_2d(grid_field: np.ndarray, ix: np.ndarray, iy: np.ndarray,
              wts: np.ndarray) -> np.ndarray:
    return np.sum(wts * grid_field[ix, iy], axis=1)


def build_2d_nufft(pts: np.ndarray, vol: np.ndarray, delta: float,
                   oversample: int, dx_base: float, scheme: str,
                   kernel_kind: str = "c2_cubic_bump"):
    """Build 2D NUFFT-PDDO shape matrices A~_i via 15 unique 2D rfft2/irfft2 convolutions."""
    N = pts.shape[0]
    m = len(MONOMIALS_2D_Q2)
    h_g = dx_base / oversample
    N_g = int(round(1.0 / h_g)) + 1
    M_half = int(math.ceil(delta / h_g)) + 2
    N_pad = next_pow2(N_g + 2 * M_half + 4)

    ix, iy, wts, h_rad, lin_err = build_2d_transfer(pts, N_g, h_g, scheme)

    offsets = np.arange(N_pad)
    signed = np.where(offsets <= N_pad // 2, offsets, offsets - N_pad)
    xi_1d = signed * h_g
    SX, SY = np.meshgrid(xi_1d, xi_1d, indexing="ij")
    R = np.hypot(SX, SY)
    W_g = weight_kernel(R, delta, kernel_kind)
    sx_n = SX / delta
    sy_n = SY / delta

    # Unique multi-index sums (a1+a2, b1+b2) for 2D quadratic basis (15 unique kernels)
    unique_pairs = sorted({
        (a1 + a2, b1 + b2)
        for (a1, b1) in MONOMIALS_2D_Q2
        for (a2, b2) in MONOMIALS_2D_Q2
    })
    assert len(unique_pairs) == 15

    K_hat_conj = {}
    for (pa, pb) in unique_pairs:
        K_ab = (sx_n ** pa) * (sy_n ** pb) * W_g
        K_hat_conj[(pa, pb)] = np.conj(np.fft.rfft2(K_ab))

    rho_1 = spread_2d(vol, ix, iy, wts, N_pad)
    rho_1_hat = np.fft.rfft2(rho_1)

    conv_vals = {}
    for pair in unique_pairs:
        corr = np.fft.irfft2(K_hat_conj[pair] * rho_1_hat, s=(N_pad, N_pad))
        conv_vals[pair] = interp_2d(corr, ix, iy, wts)

    A_til = np.zeros((N, m, m), dtype=np.float64)
    for q, (a1, b1) in enumerate(MONOMIALS_2D_Q2):
        for r, (a2, b2) in enumerate(MONOMIALS_2D_Q2):
            A_til[:, q, r] = conv_vals[(a1 + a2, b1 + b2)]
    A_til_inv = np.linalg.inv(A_til)
    return {
        "A_til": A_til,
        "A_til_inv": A_til_inv,
        "K_hat_conj": K_hat_conj,
        "ix": ix,
        "iy": iy,
        "wts": wts,
        "N_pad": N_pad,
        "N_g": N_g,
        "h_g": h_g,
        "h_S": h_rad,
        "h_T": h_rad,
        "lin_err": lin_err,
        "vol": vol,
    }


def apply_2d_nufft_laplacian(u: np.ndarray, ctx: dict, delta: float):
    """Apply 2D NUFFT-PDDO Laplacian operator."""
    A_til_inv = ctx["A_til_inv"]
    m = len(MONOMIALS_2D_Q2)
    b_lap = np.array([0.0, 0.0, 0.0, 2.0 / (delta ** 2), 0.0, 2.0 / (delta ** 2)])

    rho_f = spread_2d(ctx["vol"] * u, ctx["ix"], ctx["iy"], ctx["wts"], ctx["N_pad"])
    rho_f_hat = np.fft.rfft2(rho_f)

    mom_til = np.zeros((len(u), m), dtype=np.float64)
    for q, pair in enumerate(MONOMIALS_2D_Q2):
        corr_q = np.fft.irfft2(ctx["K_hat_conj"][pair] * rho_f_hat, s=(ctx["N_pad"], ctx["N_pad"]))
        mom_til[:, q] = interp_2d(corr_q, ctx["ix"], ctx["iy"], ctx["wts"])

    c_til = np.einsum("iqr,ir->iq", A_til_inv, mom_til)
    lap = c_til @ b_lap
    return lap, mom_til, c_til


def solve_2d_poisson_gmres(pts: np.ndarray, is_bdy: np.ndarray, dx: float,
                           apply_lap, rtol: float = 1e-12,
                           restart: int = 100, maxiter: int = 1000):
    """Solve -Delta u = 2 pi^2 sin(pi x) sin(pi y) on L-shape with Dirichlet BCs via GMRES."""
    N = pts.shape[0]
    u_exact = np.sin(math.pi * pts[:, 0]) * np.sin(math.pi * pts[:, 1]) + pts[:, 0] ** 2 - pts[:, 1] ** 2
    rhs_f = 2.0 * (math.pi ** 2) * np.sin(math.pi * pts[:, 0]) * np.sin(math.pi * pts[:, 1])
    bdy_scale = 1.0 / (dx * dx)

    rhs = rhs_f.copy()
    rhs[is_bdy] = bdy_scale * u_exact[is_bdy]

    def matvec(v):
        lap = apply_lap(v)
        out = -lap
        out[is_bdy] = bdy_scale * v[is_bdy]
        return out

    op = LinearOperator((N, N), matvec=matvec, dtype=np.float64)
    u_sol, info = gmres(op, rhs, rtol=rtol, atol=0.0, restart=restart, maxiter=maxiter)
    assert info == 0, f"GMRES did not converge (info={info})"
    return u_sol, u_exact


# ---------------------------------------------------------------------------
# Lean Bound Verification Helpers
# ---------------------------------------------------------------------------

def verify_lean_bounds(A_dir: np.ndarray, A_inv_dir: np.ndarray, mom_dir: np.ndarray,
                       deriv_dir: np.ndarray, A_til: np.ndarray, mom_til: np.ndarray,
                       c_til: np.ndarray, deriv_til: np.ndarray, b_vec: np.ndarray):
    """Verify perturbed_pddo_error_bound and nufft_shapeMatrix_coercive at every particle."""
    N, m, _ = A_dir.shape
    a_dir = np.einsum("iqr,r->iq", A_inv_dir, b_vec)  # a_i = A_i^{-1} b
    a_l1 = np.sum(np.abs(a_dir), axis=1)
    c_til_l1 = np.sum(np.abs(c_til), axis=1)

    eps_m_i = np.max(np.abs(mom_dir - mom_til), axis=1)
    eps_A_i = np.max(np.abs(A_dir - A_til), axis=(1, 2))
    actual_err_i = np.abs(deriv_dir - deriv_til)
    lean_rhs_i = a_l1 * (eps_m_i + eps_A_i * c_til_l1)

    # perturbed_pddo_error_bound: actual_err_i <= lean_rhs_i (up to float64 roundoff)
    bound_ratio = actual_err_i / np.maximum(lean_rhs_i, 1e-30)
    max_violation_pert = float(np.max(actual_err_i - lean_rhs_i))
    assert max_violation_pert <= 1e-11, f"perturbed_pddo_error_bound violated: {max_violation_pert}"

    # nufft_shapeMatrix_coercive: lam_min(A_til_sym) >= lam_min(A_dir) - m * eps_A_i
    lam_min_dir = np.linalg.eigvalsh(0.5 * (A_dir + np.swapaxes(A_dir, 1, 2)))[:, 0]
    lam_min_til = np.linalg.eigvalsh(0.5 * (A_til + np.swapaxes(A_til, 1, 2)))[:, 0]
    coerc_lb = lam_min_dir - m * eps_A_i
    max_violation_coerc = float(np.max(coerc_lb - lam_min_til))
    assert max_violation_coerc <= 1e-12, f"nufft_shapeMatrix_coercive violated: {max_violation_coerc}"

    return {
        "max_actual_err": float(np.max(actual_err_i)),
        "max_lean_bound": float(np.max(lean_rhs_i)),
        "median_tightness_ratio": float(np.median(bound_ratio)),
        "max_perturbation_violation": max_violation_pert,
        "min_lam_dir": float(np.min(lam_min_dir)),
        "min_lam_til": float(np.min(lam_min_til)),
        "min_coerc_lower_bound": float(np.min(coerc_lb)),
        "max_coercivity_violation": max_violation_coerc,
    }


# ---------------------------------------------------------------------------
# Main Experiment Runners
# ---------------------------------------------------------------------------

def run_1d_experiments(cfg: dict, kernel_kind: str = "c2_cubic_bump") -> dict:
    print("=== [1D] Perturbed Nonuniform Point Cloud NUFFT-PDDO Convergence ===")
    N = cfg["N"]
    order = cfg["order"]
    delta_factor = cfg["delta_factor"]
    alpha = cfg["perturbation_alpha"]
    seed = cfg["seed"]
    oversamples = cfg["oversampling_factors"]
    min_r = cfg["slope_fit_min_oversampling"]

    # 1a. Zero-radius exactness check (alpha = 0, oversample = 1)
    x0, vol0, dx0 = make_1d_point_cloud(N, alpha=0.0, seed=seed)
    delta0 = delta_factor * dx0
    f0 = np.sin(math.pi * x0) + 0.5 * np.cos(2.0 * math.pi * x0) + x0 ** 2
    A0_dir, A0_inv, w0, P0 = build_1d_direct_nonuniform(x0, vol0, delta0, order, kernel_kind)
    d2_0_dir, _ = apply_1d_direct_nonuniform(f0, A0_inv, w0, P0, delta0, 2)
    u0_dir = solve_1d_bvp_matrix(
        x0,
        lambda v: apply_1d_direct_nonuniform(v, A0_inv, w0, P0, delta0, 1)[0],
        lambda v: apply_1d_direct_nonuniform(v, A0_inv, w0, P0, delta0, 2)[0],
    )
    zero_radius_results = {}
    for scheme in ["ngp", "linear"]:
        ctx0 = build_1d_nufft(x0, vol0, delta0, order, 1, dx0, scheme, kernel_kind)
        d2_0_til, _, _ = apply_1d_nufft(f0, ctx0, delta0, 2)
        u0_til = solve_1d_bvp_matrix(
            x0,
            lambda v, c=ctx0: apply_1d_nufft(v, c, delta0, 1)[0],
            lambda v, c=ctx0: apply_1d_nufft(v, c, delta0, 2)[0],
        )
        err_A = float(np.max(np.abs(A0_dir - ctx0["A_til"])))
        err_d2 = float(np.max(np.abs(d2_0_dir - d2_0_til)))
        err_u = float(np.max(np.abs(u0_dir - u0_til)))
        assert ctx0["h_S"] < 1e-14 and ctx0["h_T"] < 1e-14
        assert err_A < 1e-13 and err_d2 < 1e-10 and err_u < 1e-10
        zero_radius_results[scheme] = {
            "h_S_plus_h_T": ctx0["h_S"] + ctx0["h_T"],
            "err_A": err_A,
            "err_D2": err_d2,
            "err_u_bvp": err_u,
        }
        print(f"  Zero-radius ({scheme:6s}): hS+hT={ctx0['h_S']+ctx0['h_T']:.2e}, "
              f"err_A={err_A:.2e}, err_D2={err_d2:.2e}, err_u_BVP={err_u:.2e}")

    # 1b. Perturbed point cloud convergence sweep
    x, vol, dx = make_1d_point_cloud(N, alpha=alpha, seed=seed)
    delta = delta_factor * dx
    f_val = np.sin(math.pi * x) + 0.5 * np.cos(2.0 * math.pi * x) + x ** 2
    A_dir, A_inv_dir, w_dir, P_dir = build_1d_direct_nonuniform(x, vol, delta, order, kernel_kind)
    d1_dir, _ = apply_1d_direct_nonuniform(f_val, A_inv_dir, w_dir, P_dir, delta, 1)
    d2_dir, mom_dir = apply_1d_direct_nonuniform(f_val, A_inv_dir, w_dir, P_dir, delta, 2)
    u_dir = solve_1d_bvp_matrix(
        x,
        lambda v: apply_1d_direct_nonuniform(v, A_inv_dir, w_dir, P_dir, delta, 1)[0],
        lambda v: apply_1d_direct_nonuniform(v, A_inv_dir, w_dir, P_dir, delta, 2)[0],
    )
    b2 = np.array([0.0, 0.0, 2.0 / (delta ** 2)])

    schemes_out = {}
    for scheme in ["ngp", "linear"]:
        rows = []
        print(f"\n  --- 1D Scheme: {scheme} (alpha={alpha}, N={N}, delta={delta:.4f}) ---")
        for r in oversamples:
            ctx = build_1d_nufft(x, vol, delta, order, r, dx, scheme, kernel_kind)
            d1_til, _, _ = apply_1d_nufft(f_val, ctx, delta, 1)
            d2_til, mom_til, c_til = apply_1d_nufft(f_val, ctx, delta, 2)
            u_til = solve_1d_bvp_matrix(
                x,
                lambda v, c=ctx: apply_1d_nufft(v, c, delta, 1)[0],
                lambda v, c=ctx: apply_1d_nufft(v, c, delta, 2)[0],
            )
            bounds = verify_lean_bounds(
                A_dir, A_inv_dir, mom_dir, d2_dir,
                ctx["A_til"], mom_til, c_til, d2_til, b2,
            )
            row = {
                "oversample": r,
                "N_g": ctx["N_g"],
                "N_pad": ctx["N_pad"],
                "h_g": ctx["h_g"],
                "h_S": ctx["h_S"],
                "h_T": ctx["h_T"],
                "h_sum": ctx["h_S"] + ctx["h_T"],
                "err_A": float(np.max(np.abs(A_dir - ctx["A_til"]))),
                "err_m": float(np.max(np.abs(mom_dir - mom_til))),
                "err_D1": float(np.max(np.abs(d1_dir - d1_til))),
                "err_D2": float(np.max(np.abs(d2_dir - d2_til))),
                "err_D2_l2": float(np.sqrt(np.mean((d2_dir - d2_til) ** 2))),
                "err_u_bvp": float(np.max(np.abs(u_dir - u_til))),
                "err_u_bvp_l2": float(np.sqrt(np.mean((u_dir - u_til) ** 2))),
                "lean_bounds": bounds,
            }
            rows.append(row)
            print(
                f"    r={r:2d} (hS+hT={row['h_sum']:.4e}): "
                f"err_A={row['err_A']:.3e}, err_m={row['err_m']:.3e}, "
                f"err_D2={row['err_D2']:.3e} (L2={row['err_D2_l2']:.3e}), "
                f"err_u_BVP={row['err_u_bvp']:.3e}"
            )

        fit_rows = [row for row in rows if row["oversample"] >= min_r]
        h_fit = [row["h_sum"] for row in fit_rows]
        slopes = {
            "err_A": fit_log_slope(h_fit, [row["err_A"] for row in fit_rows]),
            "err_m": fit_log_slope(h_fit, [row["err_m"] for row in fit_rows]),
            "err_D1": fit_log_slope(h_fit, [row["err_D1"] for row in fit_rows]),
            "err_D2": fit_log_slope(h_fit, [row["err_D2"] for row in fit_rows]),
            "err_D2_l2": fit_log_slope(h_fit, [row["err_D2_l2"] for row in fit_rows]),
            "err_u_bvp": fit_log_slope(h_fit, [row["err_u_bvp"] for row in fit_rows]),
            "err_u_bvp_l2": fit_log_slope(h_fit, [row["err_u_bvp_l2"] for row in fit_rows]),
        }
        print(f"    Empirical slopes (r >= {min_r}): "
              f"A={slopes['err_A']:.2f}, m={slopes['err_m']:.2f}, "
              f"D2_inf={slopes['err_D2']:.2f}, D2_L2={slopes['err_D2_l2']:.2f}, "
              f"u_BVP={slopes['err_u_bvp']:.2f}")
        schemes_out[scheme] = {"rows": rows, "slopes": slopes}

    # Verify expected theoretical orders: NGP ~ 1, linear ~ 2
    assert 0.80 <= schemes_out["ngp"]["slopes"]["err_D2_l2"] <= 1.25
    assert 0.80 <= schemes_out["ngp"]["slopes"]["err_u_bvp"] <= 1.30
    assert 1.75 <= schemes_out["linear"]["slopes"]["err_D2_l2"] <= 2.25
    assert 1.75 <= schemes_out["linear"]["slopes"]["err_u_bvp"] <= 2.50

    # 1c. Kernel regularity diagnostic: hard-cutoff Gaussian (jump exp(-4) at |xi|=delta)
    print("\n  --- 1D Kernel Regularity Diagnostic (hard-cutoff Gaussian, linear transfer) ---")
    A_h, A_inv_h, w_h, P_h = build_1d_direct_nonuniform(x, vol, delta, order, "hard_cutoff_gaussian")
    d2_h_dir, _ = apply_1d_direct_nonuniform(f_val, A_inv_h, w_h, P_h, delta, 2)
    hard_rows = []
    for r in oversamples:
        ctx_h = build_1d_nufft(x, vol, delta, order, r, dx, "linear", "hard_cutoff_gaussian")
        d2_h_til, _, _ = apply_1d_nufft(f_val, ctx_h, delta, 2)
        hard_rows.append({
            "oversample": r,
            "h_sum": ctx_h["h_S"] + ctx_h["h_T"],
            "err_D2": float(np.max(np.abs(d2_h_dir - d2_h_til))),
        })
        print(f"    r={r:2d} (hS+hT={hard_rows[-1]['h_sum']:.4e}): err_D2={hard_rows[-1]['err_D2']:.3e}")
    hard_fit = [row for row in hard_rows if row["oversample"] >= min_r]
    hard_slope = fit_log_slope([row["h_sum"] for row in hard_fit], [row["err_D2"] for row in hard_fit])
    print(f"    Hard-cutoff Gaussian slope (linear transfer, r >= {min_r}): {hard_slope:.2f} (degraded from O(h^2))")

    return {
        "N": N,
        "dx": dx,
        "delta": delta,
        "alpha": alpha,
        "zero_radius": zero_radius_results,
        "schemes": schemes_out,
        "hard_cutoff_diagnostic": {"rows": hard_rows, "slope_err_D2": hard_slope},
    }


def run_2d_experiments(cfg: dict, kernel_kind: str = "c2_cubic_bump") -> dict:
    print("\n=== [2D] L-Shaped Perturbed Nonuniform Point Cloud NUFFT-PDDO Convergence ===")
    n_grid = cfg["n_grid"]
    delta_factor = cfg["delta_factor"]
    alpha = cfg["perturbation_alpha"]
    seed = cfg["seed"]
    oversamples = cfg["oversampling_factors"]
    min_r = cfg["slope_fit_min_oversampling"]
    bvp_cfg = cfg["bvp"]

    # 2a. Zero-radius exactness check (alpha = 0, oversample = 1)
    pts0, is_bdy0, vol0, dx0 = make_2d_lshape_point_cloud(n_grid, alpha=0.0, seed=seed)
    delta0 = delta_factor * dx0
    u_ex0 = np.sin(math.pi * pts0[:, 0]) * np.sin(math.pi * pts0[:, 1]) + pts0[:, 0] ** 2 - pts0[:, 1] ** 2
    A0_dir, A0_inv, w0, P0 = build_2d_direct_nonuniform(pts0, vol0, delta0, kernel_kind)
    lap0_dir, _ = apply_2d_direct_laplacian(u_ex0, A0_inv, w0, P0, delta0)
    u0_dir, _ = solve_2d_poisson_gmres(
        pts0, is_bdy0, dx0,
        lambda v: apply_2d_direct_laplacian(v, A0_inv, w0, P0, delta0)[0],
        rtol=bvp_cfg["gmres_rtol"], restart=bvp_cfg["gmres_restart"], maxiter=bvp_cfg["gmres_maxiter"],
    )
    zero_radius_results = {}
    for scheme in ["ngp", "bilinear"]:
        ctx0 = build_2d_nufft(pts0, vol0, delta0, 1, dx0, scheme, kernel_kind)
        lap0_til, _, _ = apply_2d_nufft_laplacian(u_ex0, ctx0, delta0)
        u0_til, _ = solve_2d_poisson_gmres(
            pts0, is_bdy0, dx0,
            lambda v, c=ctx0: apply_2d_nufft_laplacian(v, c, delta0)[0],
            rtol=bvp_cfg["gmres_rtol"], restart=bvp_cfg["gmres_restart"], maxiter=bvp_cfg["gmres_maxiter"],
        )
        err_A = float(np.max(np.abs(A0_dir - ctx0["A_til"])))
        err_lap = float(np.max(np.abs(lap0_dir - lap0_til)))
        err_u = float(np.max(np.abs(u0_dir - u0_til)))
        assert ctx0["h_S"] < 1e-14 and ctx0["h_T"] < 1e-14
        assert err_A < 1e-13 and err_lap < 1e-10 and err_u < 1e-9
        zero_radius_results[scheme] = {
            "h_S_plus_h_T": ctx0["h_S"] + ctx0["h_T"],
            "err_A": err_A,
            "err_lap": err_lap,
            "err_u_bvp": err_u,
        }
        print(f"  Zero-radius ({scheme:8s}): hS+hT={ctx0['h_S']+ctx0['h_T']:.2e}, "
              f"err_A={err_A:.2e}, err_Lap={err_lap:.2e}, err_u_BVP={err_u:.2e}")

    # 2b. Perturbed 2D L-shaped point cloud convergence sweep
    pts, is_bdy, vol, dx = make_2d_lshape_point_cloud(n_grid, alpha=alpha, seed=seed)
    delta = delta_factor * dx
    N_act = pts.shape[0]
    u_ex = np.sin(math.pi * pts[:, 0]) * np.sin(math.pi * pts[:, 1]) + pts[:, 0] ** 2 - pts[:, 1] ** 2

    A_dir, A_inv_dir, w_dir, P_dir = build_2d_direct_nonuniform(pts, vol, delta, kernel_kind)
    lap_dir, mom_dir = apply_2d_direct_laplacian(u_ex, A_inv_dir, w_dir, P_dir, delta)
    u_dir, _ = solve_2d_poisson_gmres(
        pts, is_bdy, dx,
        lambda v: apply_2d_direct_laplacian(v, A_inv_dir, w_dir, P_dir, delta)[0],
        rtol=bvp_cfg["gmres_rtol"], restart=bvp_cfg["gmres_restart"], maxiter=bvp_cfg["gmres_maxiter"],
    )
    b_lap = np.array([0.0, 0.0, 0.0, 2.0 / (delta ** 2), 0.0, 2.0 / (delta ** 2)])

    schemes_out = {}
    for scheme in ["ngp", "bilinear"]:
        rows = []
        print(f"\n  --- 2D Scheme: {scheme} (alpha={alpha}, N_act={N_act}, delta={delta:.4f}) ---")
        for r in oversamples:
            t0 = time.perf_counter()
            ctx = build_2d_nufft(pts, vol, delta, r, dx, scheme, kernel_kind)
            lap_til, mom_til, c_til = apply_2d_nufft_laplacian(u_ex, ctx, delta)
            u_til, _ = solve_2d_poisson_gmres(
                pts, is_bdy, dx,
                lambda v, c=ctx: apply_2d_nufft_laplacian(v, c, delta)[0],
                rtol=bvp_cfg["gmres_rtol"], restart=bvp_cfg["gmres_restart"], maxiter=bvp_cfg["gmres_maxiter"],
            )
            elapsed = time.perf_counter() - t0
            bounds = verify_lean_bounds(
                A_dir, A_inv_dir, mom_dir, lap_dir,
                ctx["A_til"], mom_til, c_til, lap_til, b_lap,
            )
            row = {
                "oversample": r,
                "N_g": ctx["N_g"],
                "N_pad": ctx["N_pad"],
                "h_g": ctx["h_g"],
                "h_S": ctx["h_S"],
                "h_T": ctx["h_T"],
                "h_sum": ctx["h_S"] + ctx["h_T"],
                "err_A": float(np.max(np.abs(A_dir - ctx["A_til"]))),
                "err_m": float(np.max(np.abs(mom_dir - mom_til))),
                "err_lap": float(np.max(np.abs(lap_dir - lap_til))),
                "err_lap_l2": float(np.sqrt(np.mean((lap_dir - lap_til) ** 2))),
                "err_u_bvp": float(np.max(np.abs(u_dir - u_til))),
                "err_u_bvp_l2": float(np.sqrt(np.mean((u_dir - u_til) ** 2))),
                "elapsed_s": elapsed,
                "lean_bounds": bounds,
            }
            rows.append(row)
            print(
                f"    r={r:2d} (grid {ctx['N_g']:3d}^2, pad {ctx['N_pad']:3d}^2, hS+hT={row['h_sum']:.4e}): "
                f"err_A={row['err_A']:.3e}, err_Lap={row['err_lap']:.3e} (L2={row['err_lap_l2']:.3e}), "
                f"err_u_BVP={row['err_u_bvp']:.3e} ({elapsed:.2f}s)"
            )

        fit_rows = [row for row in rows if row["oversample"] >= min_r]
        h_fit = [row["h_sum"] for row in fit_rows]
        slopes = {
            "err_A": fit_log_slope(h_fit, [row["err_A"] for row in fit_rows]),
            "err_m": fit_log_slope(h_fit, [row["err_m"] for row in fit_rows]),
            "err_lap": fit_log_slope(h_fit, [row["err_lap"] for row in fit_rows]),
            "err_lap_l2": fit_log_slope(h_fit, [row["err_lap_l2"] for row in fit_rows]),
            "err_u_bvp": fit_log_slope(h_fit, [row["err_u_bvp"] for row in fit_rows]),
            "err_u_bvp_l2": fit_log_slope(h_fit, [row["err_u_bvp_l2"] for row in fit_rows]),
        }
        print(f"    Empirical slopes (r >= {min_r}): "
              f"A={slopes['err_A']:.2f}, m={slopes['err_m']:.2f}, "
              f"Lap_inf={slopes['err_lap']:.2f}, Lap_L2={slopes['err_lap_l2']:.2f}, "
              f"u_BVP={slopes['err_u_bvp']:.2f}")
        schemes_out[scheme] = {"rows": rows, "slopes": slopes}

    assert 0.80 <= schemes_out["ngp"]["slopes"]["err_lap_l2"] <= 1.25
    assert 0.80 <= schemes_out["ngp"]["slopes"]["err_u_bvp"] <= 1.35
    assert 1.75 <= schemes_out["bilinear"]["slopes"]["err_lap_l2"] <= 2.30
    assert 1.75 <= schemes_out["bilinear"]["slopes"]["err_u_bvp"] <= 2.60

    return {
        "n_grid": n_grid,
        "N_act": N_act,
        "dx": dx,
        "delta": delta,
        "alpha": alpha,
        "pts": pts,
        "is_bdy": is_bdy,
        "zero_radius": zero_radius_results,
        "schemes": schemes_out,
    }


# ---------------------------------------------------------------------------
# Plotting
# ---------------------------------------------------------------------------

def make_figure(res_1d: dict, res_2d: dict, png_path: Path, pdf_path: Path):
    plt.rcParams.update({
        "font.size": 9,
        "axes.titlesize": 9.5,
        "axes.labelsize": 9,
        "legend.fontsize": 7.5,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "lines.linewidth": 1.6,
        "lines.markersize": 5,
    })

    fig, axes = plt.subplots(2, 2, figsize=(9.6, 7.6), constrained_layout=True)

    # Panel (a): 1D NUFFT-PDDO convergence
    ax = axes[0, 0]
    r1_ngp = res_1d["schemes"]["ngp"]["rows"]
    r1_lin = res_1d["schemes"]["linear"]["rows"]
    s1_ngp = res_1d["schemes"]["ngp"]["slopes"]
    s1_lin = res_1d["schemes"]["linear"]["slopes"]

    h_ngp = np.array([r["h_sum"] for r in r1_ngp])
    h_lin = np.array([r["h_sum"] for r in r1_lin])
    ax.loglog(h_ngp, [r["err_D2"] for r in r1_ngp], "o-", color="#d62728",
              label=f"NGP $D^2 f$ (slope {s1_ngp['err_D2']:.2f})")
    ax.loglog(h_ngp, [r["err_u_bvp"] for r in r1_ngp], "o--", color="#ff7f0e", alpha=0.85,
              label=f"NGP BVP $u$ (slope {s1_ngp['err_u_bvp']:.2f})")
    ax.loglog(h_lin, [r["err_D2"] for r in r1_lin], "s-", color="#1f77b4",
              label=f"Linear $D^2 f$ (slope {s1_lin['err_D2']:.2f})")
    ax.loglog(h_lin, [r["err_u_bvp"] for r in r1_lin], "s--", color="#2ca02c", alpha=0.85,
              label=f"Linear BVP $u$ (slope {s1_lin['err_u_bvp']:.2f})")

    # Reference slopes
    h_ref = np.array([h_ngp[-1], h_lin[0]])
    ax.loglog(h_ref, 0.55 * r1_ngp[1]["err_D2"] * (h_ref / r1_ngp[1]["h_sum"]) ** 1,
              ":", color="gray", lw=1.2, label=r"$O(h_S + h_T)$ ref")
    ax.loglog(h_ref, 0.35 * r1_lin[1]["err_D2"] * (h_ref / r1_lin[1]["h_sum"]) ** 2,
              "-.", color="black", lw=1.1, label=r"$O((h_S + h_T)^2)$ ref")
    ax.set_xlabel(r"Transfer radius $h_S + h_T$")
    ax.set_ylabel(r"$\ell^\infty$ error vs. direct PDDO")
    ax.set_title(r"(a) 1D perturbed cloud ($N=65$, $\alpha=0.30$)")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax.legend(loc="lower right", frameon=True, framealpha=0.9)

    # Panel (b): 2D L-shaped perturbed point cloud
    ax = axes[0, 1]
    pts = res_2d["pts"]
    is_bdy = res_2d["is_bdy"]
    ax.scatter(pts[~is_bdy, 0], pts[~is_bdy, 1], s=14, color="#1f77b4", alpha=0.85, label="Interior (perturbed)")
    ax.scatter(pts[is_bdy, 0], pts[is_bdy, 1], s=16, color="#d62728", marker="s", label="Boundary (tangential)")
    # Draw cutout box
    rect = plt.Rectangle((0.5, 0.5), 0.5, 0.5, facecolor="#eeeeee", edgecolor="#666666", ls="--", lw=1.0)
    ax.add_patch(rect)
    ax.text(0.75, 0.75, r"$\chi = 0$" + "\n(cutout)", ha="center", va="center", fontsize=8.5, color="#444444")
    ax.set_xlim(-0.04, 1.04)
    ax.set_ylim(-0.04, 1.04)
    ax.set_aspect("equal")
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$y$")
    ax.set_title(rf"(b) 2D L-shaped perturbed cloud ($N_{{act}}={res_2d['N_act']}$, $\alpha={res_2d['alpha']:.2f}$)")
    ax.legend(loc="upper right", frameon=True, framealpha=0.9)
    ax.grid(True, ls=":", alpha=0.35)

    # Panel (c): 2D L-shaped NUFFT-PDDO convergence
    ax = axes[1, 0]
    r2_ngp = res_2d["schemes"]["ngp"]["rows"]
    r2_bil = res_2d["schemes"]["bilinear"]["rows"]
    s2_ngp = res_2d["schemes"]["ngp"]["slopes"]
    s2_bil = res_2d["schemes"]["bilinear"]["slopes"]

    h2_ngp = np.array([r["h_sum"] for r in r2_ngp])
    h2_bil = np.array([r["h_sum"] for r in r2_bil])
    ax.loglog(h2_ngp, [r["err_lap"] for r in r2_ngp], "o-", color="#d62728",
              label=f"NGP $D^\\Delta u$ (slope {s2_ngp['err_lap']:.2f})")
    ax.loglog(h2_ngp, [r["err_u_bvp"] for r in r2_ngp], "o--", color="#ff7f0e", alpha=0.85,
              label=f"NGP Poisson $u$ (slope {s2_ngp['err_u_bvp']:.2f})")
    ax.loglog(h2_bil, [r["err_lap"] for r in r2_bil], "s-", color="#1f77b4",
              label=f"Bilinear $D^\\Delta u$ (slope {s2_bil['err_lap']:.2f})")
    ax.loglog(h2_bil, [r["err_u_bvp"] for r in r2_bil], "s--", color="#2ca02c", alpha=0.85,
              label=f"Bilinear Poisson $u$ (slope {s2_bil['err_u_bvp']:.2f})")

    h2_ref = np.array([h2_ngp[-1], h2_bil[0]])
    ax.loglog(h2_ref, 0.55 * r2_ngp[1]["err_lap"] * (h2_ref / r2_ngp[1]["h_sum"]) ** 1,
              ":", color="gray", lw=1.2, label=r"$O(h_S + h_T)$ ref")
    ax.loglog(h2_ref, 0.35 * r2_bil[1]["err_lap"] * (h2_ref / r2_bil[1]["h_sum"]) ** 2,
              "-.", color="black", lw=1.1, label=r"$O((h_S + h_T)^2)$ ref")
    ax.set_xlabel(r"Transfer radius $h_S + h_T$")
    ax.set_ylabel(r"$\ell^\infty$ error vs. direct PDDO")
    ax.set_title(r"(c) 2D L-shaped NUFFT-PDDO & Poisson BVP")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax.legend(loc="lower right", frameon=True, framealpha=0.9)

    # Panel (d): Lean perturbation bound & kernel regularity diagnostic (1D linear)
    ax = axes[1, 1]
    lean_rhs = [r["lean_bounds"]["max_lean_bound"] for r in r1_lin]
    actual_1d = [r["err_D2"] for r in r1_lin]
    hard_rows = res_1d["hard_cutoff_diagnostic"]["rows"]
    hard_slope = res_1d["hard_cutoff_diagnostic"]["slope_err_D2"]

    ax.loglog(h_lin, lean_rhs, "^--", color="#9467bd",
              label=r"Lean bound $\|a_i\|_1(\varepsilon_m + \varepsilon_A \|\tilde{c}_i\|_1)$")
    ax.loglog(h_lin, actual_1d, "s-", color="#1f77b4",
              label=rf"$C^2$ cubic-bump kernel (slope {s1_lin['err_D2']:.2f})")
    ax.loglog([r["h_sum"] for r in hard_rows], [r["err_D2"] for r in hard_rows],
              "d:", color="#8c564b",
              label=rf"Hard-cutoff Gaussian (slope {hard_slope:.2f})")
    ax.set_xlabel(r"Transfer radius $h_S + h_T$")
    ax.set_ylabel(r"Max error / Lean upper bound ($D^2 f$)")
    ax.set_title(r"(d) Lean bound tightness & kernel smoothness (1D linear)")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax.legend(loc="lower right", frameon=True, framealpha=0.9)

    png_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(png_path, dpi=220)
    fig.savefig(pdf_path)
    plt.close(fig)
    print(f"\nSaved figures: {png_path} and {pdf_path}")


def main():
    script_dir = Path(__file__).resolve().parent
    default_cfg = script_dir / "configs" / "nufft_convergence_config.json"

    parser = argparse.ArgumentParser(description="Verify NUFFT-PDDO convergence on 1D/2D nonuniform point clouds.")
    parser.add_argument("--config", type=Path, default=default_cfg, help="Path to JSON config file.")
    args = parser.parse_args()

    with open(args.config, "r", encoding="utf-8") as f:
        cfg = json.load(f)

    pkg_root = script_dir.parent
    results_json = pkg_root / cfg["outputs"]["results_json"]
    figure_png = pkg_root / cfg["outputs"]["figure_png"]
    figure_pdf = pkg_root / cfg["outputs"]["figure_pdf"]

    t_start = time.perf_counter()
    kernel_kind = cfg["kernel"]["primary_name"]
    res_1d = run_1d_experiments(cfg["case_1d"], kernel_kind=kernel_kind)
    res_2d = run_2d_experiments(cfg["case_2d"], kernel_kind=kernel_kind)
    total_time = time.perf_counter() - t_start

    make_figure(res_1d, res_2d, figure_png, figure_pdf)

    # Strip numpy arrays before JSON serialization
    res_2d_json = {k: v for k, v in res_2d.items() if k not in ("pts", "is_bdy")}
    payload = {
        "config_file": str(args.config.relative_to(pkg_root)) if args.config.is_relative_to(pkg_root) else str(args.config),
        "total_runtime_s": total_time,
        "case_1d": res_1d,
        "case_2d": res_2d_json,
    }
    results_json.parent.mkdir(parents=True, exist_ok=True)
    with open(results_json, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved results JSON: {results_json} (total runtime: {total_time:.2f}s)")
    print("\nALL NUFFT-PDDO CONVERGENCE & LEAN BOUND CHECKS PASSED.")


if __name__ == "__main__":
    main()
