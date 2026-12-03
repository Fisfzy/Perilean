"""Numerical verification of FFT-PDDO vs original direct-sum PDDO on PDE solving.

Verifies that FFT-PDDO (zero-padded circular convolution with domain indicator chi)
reproduces original direct-sum PDDO to machine precision (~1e-13 - 1e-15) across:
  1. 1D 2nd-order BVP (-u'' + 2u = f) with mixed Dirichlet + Neumann BCs
  2. 1D 4th-order Euler-Bernoulli beam PDE (u'''' = q) with clamped/simply-supported BCs
  3. 1D time-dependent wave PDE (u_tt = c^2 u_xx) over 200 explicit central-difference steps
  4. 2D Poisson PDE (-Delta u = f) on an L-shaped domain with chi-masked truncated families
  5. Broken-bond Sherman-Morrison-Woodbury update vs direct damaged PDDO
"""

import math
import time
import numpy as np
from scipy.sparse.linalg import LinearOperator, gmres


# ---------------------------------------------------------------------------
# 1D PDDO helpers (Direct vs FFT)
# ---------------------------------------------------------------------------

def build_1d_direct(x, dx, delta, order):
    """Build direct-sum 1D PDDO shape matrices A_i and PD functions g_p(i, j)."""
    N = len(x)
    m = order + 1
    A = np.zeros((N, m, m))
    W = np.zeros((N, N))
    Xi = x[None, :] - x[:, None]  # xi_ij = x_j - x_i
    mask = np.abs(Xi) <= delta + 1e-12
    W[mask] = np.exp(-4.0 * (Xi[mask] / delta) ** 2) * dx

    # Scaled monomials (xi / delta)^q for conditioning; rescale derivatives by delta^(-p)
    P = np.stack([(Xi / delta) ** q for q in range(m)], axis=-1)  # (N, N, m)
    for i in range(N):
        nbrs = np.where(mask[i])[0]
        Pi = P[i, nbrs, :]  # (M_i, m)
        wi = W[i, nbrs]     # (M_i,)
        A[i] = (Pi.T * wi) @ Pi
    A_inv = np.linalg.inv(A)
    return A, A_inv, W, P, mask


def apply_1d_direct(u, A_inv, W, P, delta, deriv_order):
    """Direct-sum 1D PDDO derivative D^p u."""
    N, m, _ = A_inv.shape
    b = np.zeros(m)
    b[deriv_order] = math.factorial(deriv_order) / (delta ** deriv_order)
    # m_i(q) = sum_j u_j W_ij P_q(xi_ij)
    mom = np.einsum("j,ij,ijq->iq", u, W, P)
    # D^p u_i = b^T A_i^{-1} m_i
    return np.einsum("q,iqr,ir->i", b, A_inv, mom)


def build_1d_fft(N, dx, delta, order):
    """Build 1D FFT-PDDO shape matrices via zero-padded circular correlation."""
    m = order + 1
    M_half = int(np.floor(delta / dx + 1e-12))
    # Zero-padded grid length >= N + 2 * M_half to prevent wrap-around
    N_pad = 1
    while N_pad < N + 2 * M_half:
        N_pad *= 2

    chi = np.zeros(N_pad)
    chi[:N] = 1.0
    chi_hat = np.fft.rfft(chi)

    # Kernels K_q(xi) for q = 0 .. 2*(m-1) using Hankel reduction
    # Circular correlation: sum_j K(j - i) g(j) = IDFT( conj(DFT(K)) * DFT(g) )
    offsets = np.arange(N_pad)
    signed_idx = np.where(offsets <= N_pad // 2, offsets, offsets - N_pad)
    xi = signed_idx * dx
    w_kernel = np.where(np.abs(xi) <= delta + 1e-12,
                        np.exp(-4.0 * (xi / delta) ** 2) * dx, 0.0)

    K_hat_conj = {}
    for s in range(2 * m - 1):
        K_s = ((xi / delta) ** s) * w_kernel
        K_hat_conj[s] = np.conj(np.fft.rfft(K_s))

    # Shape matrix entries A_i(q, r) = corr(K_{q+r}, chi)[i]
    hankel_vals = [np.fft.irfft(K_hat_conj[s] * chi_hat, n=N_pad)[:N]
                   for s in range(2 * m - 1)]
    A = np.zeros((N, m, m))
    for q in range(m):
        for r in range(m):
            A[:, q, r] = hankel_vals[q + r]
    A_inv = np.linalg.inv(A)
    return A, A_inv, K_hat_conj, N_pad


def apply_1d_fft(u, A_inv, K_hat_conj, N_pad, delta, deriv_order):
    """FFT-PDDO derivative D^p u via m FFTs + pointwise m x m solve."""
    N, m, _ = A_inv.shape
    b = np.zeros(m)
    b[deriv_order] = math.factorial(deriv_order) / (delta ** deriv_order)

    u_pad = np.zeros(N_pad)
    u_pad[:N] = u  # chi * u
    u_hat = np.fft.rfft(u_pad)

    mom = np.zeros((N, m))
    for q in range(m):
        mom[:, q] = np.fft.irfft(K_hat_conj[q] * u_hat, n=N_pad)[:N]

    return np.einsum("q,iqr,ir->i", b, A_inv, mom)


def assemble_matrix_from_matvec(N, matvec):
    """Assemble exact N x N operator matrix by applying matvec to basis vectors."""
    M = np.zeros((N, N))
    e = np.zeros(N)
    for j in range(N):
        e[j] = 1.0
        M[:, j] = matvec(e)
        e[j] = 0.0
    return M


# ---------------------------------------------------------------------------
# Case 1: 1D 2nd-order BVP: -u'' + 2u = f(x), u(0)=0, u'(1)=pi*cos(pi)
# ---------------------------------------------------------------------------

def test_case1_1d_2nd_order_bvp():
    N = 101
    x = np.linspace(0.0, 1.0, N)
    dx = x[1] - x[0]
    delta = 3.01 * dx
    order = 2

    u_exact = np.sin(np.pi * x) + 0.5 * x ** 2
    rhs_int = (np.pi ** 2 + 2.0) * np.sin(np.pi * x) - 1.0 + x ** 2
    bc_left = 0.0
    bc_right = -np.pi + 1.0  # u'(1) = pi cos(pi) + 1

    A_dir, Ainv_dir, W, P, _ = build_1d_direct(x, dx, delta, order)
    A_fft, Ainv_fft, K_conj, N_pad = build_1d_fft(N, dx, delta, order)
    err_A = np.max(np.abs(A_fft - A_dir))

    def L_direct(u):
        out = -apply_1d_direct(u, Ainv_dir, W, P, delta, 2) + 2.0 * u
        out[0] = apply_1d_direct(u, Ainv_dir, W, P, delta, 0)[0]
        out[-1] = apply_1d_direct(u, Ainv_dir, W, P, delta, 1)[-1]
        return out

    def L_fft(u):
        out = -apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 2) + 2.0 * u
        out[0] = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 0)[0]
        out[-1] = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 1)[-1]
        return out

    rhs = rhs_int.copy()
    rhs[0] = bc_left
    rhs[-1] = bc_right

    K_dir = assemble_matrix_from_matvec(N, L_direct)
    K_fft = assemble_matrix_from_matvec(N, L_fft)
    err_op = np.max(np.abs(K_fft - K_dir))

    u_dir = np.linalg.solve(K_dir, rhs)
    u_fft = np.linalg.solve(K_fft, rhs)
    err_sol = np.max(np.abs(u_fft - u_dir))
    err_vs_exact = np.max(np.abs(u_fft - u_exact))

    # Also test matrix-free GMRES with FFT-PDDO directly (with simple row scaling)
    scale = np.ones(N)
    scale[0] = 1.0 / (dx ** 2)
    scale[-1] = 1.0 / dx
    linop = LinearOperator((N, N), matvec=lambda v: scale * L_fft(v))
    u_gmres, info = gmres(linop, scale * rhs, rtol=1e-12, atol=1e-13, restart=N, maxiter=5)
    assert info == 0, f"GMRES did not converge: info={info}"
    err_gmres = np.max(np.abs(u_gmres - u_dir))

    print(f"[Case 1] 1D 2nd-order BVP (-u''+2u=f, Dirichlet+Neumann, N={N}):")
    print(f"  max|A_fft - A_dir|        = {err_A:.3e}")
    print(f"  max|K_fft - K_dir|        = {err_op:.3e}")
    print(f"  max|u_fft - u_dir|        = {err_sol:.3e}")
    print(f"  max|u_gmres - u_dir|      = {err_gmres:.3e}")
    print(f"  max|u_fft - u_exact|      = {err_vs_exact:.3e}")
    return err_sol


# ---------------------------------------------------------------------------
# Case 2: 1D 4th-order Euler-Bernoulli Beam PDE: u'''' = q(x)
#   u(0)=0, u'(0)=0, u(1)=0, u''(1)=0  (order = 4, m = 5)
# ---------------------------------------------------------------------------

def test_case2_1d_4th_order_beam():
    N = 81
    x = np.linspace(0.0, 1.0, N)
    dx = x[1] - x[0]
    delta = 4.01 * dx
    order = 4

    # Exact polynomial solution of degree 4: u(x) = x^2 (1 - x) (x - 5/3)?
    # Better: u(x) = 2 x^4 - 5 x^3 + 3 x^2 -> u(0)=0, u'(0)=0, u(1)=0, u''(1)=24-30+6=0, u''''=48!
    u_exact = 2.0 * x ** 4 - 5.0 * x ** 3 + 3.0 * x ** 2
    q = np.full(N, 48.0)

    A_dir, Ainv_dir, W, P, _ = build_1d_direct(x, dx, delta, order)
    A_fft, Ainv_fft, K_conj, N_pad = build_1d_fft(N, dx, delta, order)
    err_A = np.max(np.abs(A_fft - A_dir))

    def L_direct(u):
        out = apply_1d_direct(u, Ainv_dir, W, P, delta, 4)
        out[0] = apply_1d_direct(u, Ainv_dir, W, P, delta, 0)[0]
        out[1] = apply_1d_direct(u, Ainv_dir, W, P, delta, 1)[0]
        out[-2] = apply_1d_direct(u, Ainv_dir, W, P, delta, 2)[-1]
        out[-1] = apply_1d_direct(u, Ainv_dir, W, P, delta, 0)[-1]
        return out

    def L_fft(u):
        out = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 4)
        out[0] = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 0)[0]
        out[1] = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 1)[0]
        out[-2] = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 2)[-1]
        out[-1] = apply_1d_fft(u, Ainv_fft, K_conj, N_pad, delta, 0)[-1]
        return out

    rhs = q.copy()
    rhs[0] = 0.0
    rhs[1] = 0.0
    rhs[-2] = 0.0
    rhs[-1] = 0.0

    K_dir = assemble_matrix_from_matvec(N, L_direct)
    K_fft = assemble_matrix_from_matvec(N, L_fft)
    u_dir = np.linalg.solve(K_dir, rhs)
    u_fft = np.linalg.solve(K_fft, rhs)

    err_sol = np.max(np.abs(u_fft - u_dir))
    err_vs_exact = np.max(np.abs(u_fft - u_exact))

    print(f"[Case 2] 1D 4th-order Beam PDE (u''''=48, clamped-simply supported, N={N}, m=5):")
    print(f"  max|A_fft - A_dir|        = {err_A:.3e}")
    print(f"  max|u_fft - u_dir|        = {err_sol:.3e}")
    print(f"  max|u_fft - u_exact|      = {err_vs_exact:.3e}  (exact deg-4 polynomial!)")
    return err_sol


# ---------------------------------------------------------------------------
# Case 3: 1D Time-Dependent Wave PDE (u_tt = u_xx), 200 explicit steps
# ---------------------------------------------------------------------------

def test_case3_1d_wave_explicit():
    N = 101
    x = np.linspace(0.0, 1.0, N)
    dx = x[1] - x[0]
    delta = 3.01 * dx
    order = 2
    dt = 0.2 * dx
    n_steps = 200

    _, Ainv_dir, W, P, _ = build_1d_direct(x, dx, delta, order)
    _, Ainv_fft, K_conj, N_pad = build_1d_fft(N, dx, delta, order)

    u0 = np.sin(np.pi * x)
    u_prev_d, u_curr_d = u0.copy(), u0.copy()
    u_prev_f, u_curr_f = u0.copy(), u0.copy()

    # First step with u_t(0)=0
    acc_d = apply_1d_direct(u0, Ainv_dir, W, P, delta, 2)
    acc_f = apply_1d_fft(u0, Ainv_fft, K_conj, N_pad, delta, 2)
    u_curr_d = u0 + 0.5 * dt ** 2 * acc_d
    u_curr_f = u0 + 0.5 * dt ** 2 * acc_f
    u_curr_d[0] = u_curr_d[-1] = 0.0
    u_curr_f[0] = u_curr_f[-1] = 0.0

    max_traj_err = np.max(np.abs(u_curr_f - u_curr_d))
    for _ in range(n_steps):
        u_next_d = 2.0 * u_curr_d - u_prev_d + dt ** 2 * apply_1d_direct(u_curr_d, Ainv_dir, W, P, delta, 2)
        u_next_f = 2.0 * u_curr_f - u_prev_f + dt ** 2 * apply_1d_fft(u_curr_f, Ainv_fft, K_conj, N_pad, delta, 2)
        u_next_d[0] = u_next_d[-1] = 0.0
        u_next_f[0] = u_next_f[-1] = 0.0
        max_traj_err = max(max_traj_err, np.max(np.abs(u_next_f - u_next_d)))
        u_prev_d, u_curr_d = u_curr_d, u_next_d
        u_prev_f, u_curr_f = u_curr_f, u_next_f

    u_exact_T = np.sin(np.pi * x) * np.cos(np.pi * (n_steps + 1) * dt)
    print(f"[Case 3] 1D Wave PDE (u_tt=u_xx, {n_steps} explicit steps, N={N}):")
    print(f"  max_{{t,i}}|u_fft - u_dir|  = {max_traj_err:.3e}")
    print(f"  max|u_fft(T) - u_exact|   = {np.max(np.abs(u_curr_f - u_exact_T)):.3e}")
    return max_traj_err


# ---------------------------------------------------------------------------
# Case 4: 2D Poisson PDE (-Delta u = f) on L-shaped domain (chi-masked!)
# ---------------------------------------------------------------------------

def test_case4_2d_lshape_poisson():
    nx, ny = 21, 21
    xs = np.linspace(0.0, 1.0, nx)
    ys = np.linspace(0.0, 1.0, ny)
    dx = xs[1] - xs[0]
    delta = 3.01 * dx
    X, Y = np.meshgrid(xs, ys, indexing="ij")

    # L-shaped domain: exclude upper-right quadrant (x > 0.5 and y > 0.5)
    in_dom = ~((X > 0.5 + 1e-12) & (Y > 0.5 + 1e-12))
    # Boundary of L-shape
    is_bc = in_dom & (
        (X <= 1e-12) | (Y <= 1e-12) |
        (X >= 1.0 - 1e-12) | (Y >= 1.0 - 1e-12) |
        ((np.abs(X - 0.5) <= 1e-12) & (Y >= 0.5 - 1e-12)) |
        ((np.abs(Y - 0.5) <= 1e-12) & (X >= 0.5 - 1e-12))
    )
    dom_idx = np.argwhere(in_dom)
    N_act = len(dom_idx)
    pts = np.stack([X[in_dom], Y[in_dom]], axis=-1)  # (N_act, 2)
    bc_mask_act = is_bc[in_dom]
    vol = dx * dx

    # 2D quadratic basis (m=6): [1, sx, sy, sx^2, sx*sy, sy^2], s = xi/delta
    m = 6
    b_lap = np.array([0.0, 0.0, 0.0, 2.0 / delta ** 2, 0.0, 2.0 / delta ** 2])

    # --- Direct 2D PDDO ---
    Xi_x = pts[None, :, 0] - pts[:, None, 0]
    Xi_y = pts[None, :, 1] - pts[:, None, 1]
    R2 = Xi_x ** 2 + Xi_y ** 2
    nbr = R2 <= delta ** 2 + 1e-12
    W_dir = np.where(nbr, np.exp(-4.0 * R2 / delta ** 2) * vol, 0.0)
    sx, sy = Xi_x / delta, Xi_y / delta
    P_dir = np.stack([np.ones_like(sx), sx, sy, sx ** 2, sx * sy, sy ** 2], axis=-1)
    A_dir = np.einsum("ij,ijq,ijr->iqr", W_dir, P_dir, P_dir)
    Ainv_dir = np.linalg.inv(A_dir)

    def apply_lap_dir(u_act):
        mom = np.einsum("j,ij,ijq->iq", u_act, W_dir, P_dir)
        return np.einsum("q,iqr,ir->i", b_lap, Ainv_dir, mom)

    # --- 2D chi-masked FFT-PDDO ---
    M_half = int(np.floor(delta / dx + 1e-12))
    Nx_pad = 1
    while Nx_pad < nx + 2 * M_half:
        Nx_pad *= 2
    Ny_pad = 1
    while Ny_pad < ny + 2 * M_half:
        Ny_pad *= 2

    chi_pad = np.zeros((Nx_pad, Ny_pad))
    chi_pad[:nx, :ny] = in_dom.astype(float)
    chi_hat = np.fft.rfft2(chi_pad)

    ox = np.arange(Nx_pad)
    oy = np.arange(Ny_pad)
    sx_idx = np.where(ox <= Nx_pad // 2, ox, ox - Nx_pad) * dx
    sy_idx = np.where(oy <= Ny_pad // 2, oy, oy - Ny_pad) * dx
    KX, KY = np.meshgrid(sx_idx, sy_idx, indexing="ij")
    KR2 = KX ** 2 + KY ** 2
    w_k = np.where(KR2 <= delta ** 2 + 1e-12, np.exp(-4.0 * KR2 / delta ** 2) * vol, 0.0)
    ksx, ksy = KX / delta, KY / delta
    basis_k = [np.ones_like(ksx), ksx, ksy, ksx ** 2, ksx * ksy, ksy ** 2]
    K_mom_conj = [np.conj(np.fft.rfft2(bk * w_k)) for bk in basis_k]

    A_fft_grid = np.zeros((nx, ny, m, m))
    for q in range(m):
        for r in range(q, m):
            K_qr_conj = np.conj(np.fft.rfft2(basis_k[q] * basis_k[r] * w_k))
            val = np.fft.irfft2(K_qr_conj * chi_hat, s=(Nx_pad, Ny_pad))[:nx, :ny]
            A_fft_grid[:, :, q, r] = val
            A_fft_grid[:, :, r, q] = val

    A_fft = A_fft_grid[in_dom]
    Ainv_fft = np.linalg.inv(A_fft)
    err_A = np.max(np.abs(A_fft - A_dir))

    def apply_lap_fft(u_act):
        u_pad = np.zeros((Nx_pad, Ny_pad))
        u_grid = np.zeros((nx, ny))
        u_grid[in_dom] = u_act
        u_pad[:nx, :ny] = u_grid  # chi * u
        u_hat = np.fft.rfft2(u_pad)
        mom = np.zeros((N_act, m))
        for q in range(m):
            mom_grid = np.fft.irfft2(K_mom_conj[q] * u_hat, s=(Nx_pad, Ny_pad))[:nx, :ny]
            mom[:, q] = mom_grid[in_dom]
        return np.einsum("q,iqr,ir->i", b_lap, Ainv_fft, mom)

    # Exact solution: u(x,y) = sin(pi x) sin(pi y) + x^2 - y^2 -> -Delta u = 2 pi^2 sin(pi x) sin(pi y)
    u_exact = np.sin(np.pi * pts[:, 0]) * np.sin(np.pi * pts[:, 1]) + pts[:, 0] ** 2 - pts[:, 1] ** 2
    rhs = 2.0 * np.pi ** 2 * np.sin(np.pi * pts[:, 0]) * np.sin(np.pi * pts[:, 1])
    rhs[bc_mask_act] = u_exact[bc_mask_act]

    def sys_dir(u):
        out = -apply_lap_dir(u)
        out[bc_mask_act] = u[bc_mask_act]
        return out

    def sys_fft(u):
        out = -apply_lap_fft(u)
        out[bc_mask_act] = u[bc_mask_act]
        return out

    # Compare matrix-free GMRES solutions with boundary row scaling
    bc_scale = np.where(bc_mask_act, 1.0 / (dx ** 2), 1.0)
    t0 = time.perf_counter()
    u_dir, info_d = gmres(
        LinearOperator((N_act, N_act), matvec=lambda v: bc_scale * sys_dir(v)),
        bc_scale * rhs, rtol=1e-12, atol=1e-13, restart=200, maxiter=20,
    )
    t_dir = time.perf_counter() - t0
    t0 = time.perf_counter()
    u_fft, info_f = gmres(
        LinearOperator((N_act, N_act), matvec=lambda v: bc_scale * sys_fft(v)),
        bc_scale * rhs, rtol=1e-12, atol=1e-13, restart=200, maxiter=20,
    )
    t_fft = time.perf_counter() - t0
    assert info_d == 0 and info_f == 0, f"2D GMRES info: dir={info_d}, fft={info_f}"

    err_op = np.max(np.abs(sys_fft(u_exact) - sys_dir(u_exact)))
    err_sol = np.max(np.abs(u_fft - u_dir))
    err_vs_exact = np.max(np.abs(u_fft - u_exact))

    print(f"[Case 4] 2D Poisson PDE on L-shaped domain (chi-masked, N_active={N_act}, m=6):")
    print(f"  max|A_fft - A_dir|        = {err_A:.3e}")
    print(f"  max|L_fft(u) - L_dir(u)|  = {err_op:.3e}")
    print(f"  max|u_fft - u_dir|        = {err_sol:.3e}")
    print(f"  max|u_fft - u_exact|      = {err_vs_exact:.3e}")
    print(f"  GMRES time (direct / fft) = {t_dir:.3f}s / {t_fft:.3f}s")
    return err_sol


# ---------------------------------------------------------------------------
# Case 5: Broken-bond Woodbury update vs direct damaged PDDO
# ---------------------------------------------------------------------------

def test_case5_broken_bonds_woodbury():
    N = 101
    x = np.linspace(0.0, 1.0, N)
    dx = x[1] - x[0]
    delta = 3.01 * dx
    order = 2
    m = order + 1

    A_dir, Ainv_dir, W, P, _ = build_1d_direct(x, dx, delta, order)
    u = np.sin(2.0 * np.pi * x) + 0.3 * x ** 2

    i = 50
    broken = [51, 52]  # break 2 bonds on node i
    # Direct damaged PDDO
    W_dmg = W.copy()
    for j in broken:
        W_dmg[i, j] = 0.0
    A_dmg_dir = (P[i].T * W_dmg[i]) @ P[i]
    Ainv_dmg_dir = np.linalg.inv(A_dmg_dir)
    mom_dmg_dir = (P[i].T * W_dmg[i]) @ u

    # Woodbury rank-k update from undamaged Ainv_dir[i]
    U = P[i, broken, :].T                 # (m, k)
    C = np.diag([-W[i, j] for j in broken])  # (k, k)
    Ainv0 = Ainv_dir[i]
    cap = np.eye(len(broken)) + C @ (U.T @ Ainv0 @ U)
    Ainv_woodbury = Ainv0 - Ainv0 @ U @ np.linalg.inv(cap) @ C @ U.T @ Ainv0
    mom0 = (P[i].T * W[i]) @ u
    mom_sparse = mom0 - sum(u[j] * W[i, j] * P[i, j] for j in broken)

    b2 = np.array([0.0, 0.0, 2.0 / delta ** 2])
    d2_dir = b2 @ (Ainv_dmg_dir @ mom_dmg_dir)
    d2_wb = b2 @ (Ainv_woodbury @ mom_sparse)

    print(f"[Case 5] Broken-bond Woodbury rank-2 update at node i={i}:")
    print(f"  max|A_inv_wb - A_inv_dir| = {np.max(np.abs(Ainv_woodbury - Ainv_dmg_dir)):.3e}")
    print(f"  |D^2_wb u - D^2_dir u|    = {abs(d2_wb - d2_dir):.3e}")
    return abs(d2_wb - d2_dir)


if __name__ == "__main__":
    e1 = test_case1_1d_2nd_order_bvp()
    e2 = test_case2_1d_4th_order_beam()
    e3 = test_case3_1d_wave_explicit()
    e4 = test_case4_2d_lshape_poisson()
    e5 = test_case5_broken_bonds_woodbury()
    assert max(e1, e2, e3, e4, e5) < 1e-10, "Mismatch exceeded tolerance!"
    print("\nALL 5 PDE VERIFICATION CASES PASSED TO MACHINE PRECISION!")
