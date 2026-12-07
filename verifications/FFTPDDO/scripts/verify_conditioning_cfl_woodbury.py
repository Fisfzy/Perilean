#!/usr/bin/env python3
"""Numerical verification for HighOrderCFL, Conditioning, and WoodburyPerturbation.

Checks:
1. Fourth-order Euler-Bernoulli beam & 2D Kirchhoff-Love plate leapfrog CFL stability,
   exact discrete energy conservation, and O(delta^2) time-step scaling.
2. Shape-matrix condition number growth near domain boundaries, corners, and crack tips,
   verifying the Lean-proved bounds:
     - lambda_max <= tr(A)
     - lambda_min(A_trunc/dmg) >= lambda_min(A) - beta
     - kappa(A) <= lamMax / (lamMin - beta)
3. Woodbury update perturbation bound ||A_dmg^{-1} - A^{-1}||_2 <= beta / (lam * (lam - beta))
   and floating-point rounding drift over accumulated broken bonds (sequential rank-1
   Sherman-Morrison vs single-shot Woodbury vs direct inversion).
"""

import numpy as np


def build_1d_pddo_system(N: int, delta_factor: float = 3.51, order: int = 4):
    """Build 1D uniform PDDO system with Gaussian weight w(xi) = exp(-4 (xi/delta)^2)."""
    x = np.linspace(0.0, 1.0, N)
    dx = x[1] - x[0]
    delta = delta_factor * dx
    m = order + 1
    xi = x[None, :] - x[:, None]  # xi[i, j] = x_j - x_i
    mask = np.abs(xi) <= delta
    w = np.where(mask, np.exp(-4.0 * (xi / delta) ** 2), 0.0) * dx
    # Scaled monomial basis P_q(xi) = (xi / delta)^q
    P = np.stack([(xi / delta) ** q for q in range(m)], axis=-1)  # (N, N, m)
    A = np.einsum("ij,ijq,ijr->iqr", w, P, P)
    return x, dx, delta, w, P, A


def build_2d_pddo_shape_matrices(nx: int, ny: int, delta_factor: float = 2.51, order: int = 2):
    """Build 2D uniform-grid PDDO shape matrices (for interior, edge, corner, crack-tip checks)."""
    xs = np.linspace(0.0, 1.0, nx)
    ys = np.linspace(0.0, 1.0, ny)
    dx = xs[1] - xs[0]
    delta = delta_factor * dx
    XX, YY = np.meshgrid(xs, ys, indexing="ij")
    pts = np.stack([XX.ravel(), YY.ravel()], axis=-1)  # (N, 2)
    N = pts.shape[0]
    dV = dx * dx
    # 2D monomial basis up to degree `order`
    exps = [(a, b) for deg in range(order + 1) for a in range(deg + 1) for b in [deg - a]]
    m = len(exps)

    diff = pts[None, :, :] - pts[:, None, :]  # (N, N, 2)
    r = np.linalg.norm(diff, axis=-1)
    w = np.where(r <= delta, np.exp(-4.0 * (r / delta) ** 2), 0.0) * dV
    P = np.stack(
        [(diff[:, :, 0] / delta) ** a * (diff[:, :, 1] / delta) ** b for a, b in exps],
        axis=-1,
    )
    A = np.einsum("ij,ijq,ijr->iqr", w, P, P)
    return pts, dx, delta, w, P, A, exps


def test_fourth_order_cfl():
    """Verify 4th-order beam & 2D plate CFL conditions, energy conservation, and O(delta^2) scaling."""
    print("=== [Test 1] Fourth-Order Beam / Plate CFL & Discrete Energy Conservation ===")
    # 1a. Periodic 1D Euler-Bernoulli beam: u_tt + kappa^2 D^4 u = 0
    # Build symmetric periodic 4th-order PDDO operator on N nodes
    kappa = 1.5
    dt_crit_list = []
    delta_list = []
    for N in [32, 64, 128]:
        L_len = 1.0
        dx = L_len / N
        delta = 4.01 * dx
        order = 4
        m = order + 1
        # Periodic signed displacement on [0, 1)
        idx = np.arange(N)
        didx = (idx[None, :] - idx[:, None] + N // 2) % N - N // 2
        xi = didx * dx
        w = np.where(np.abs(xi) <= delta, np.exp(-4.0 * (xi / delta) ** 2), 0.0) * dx
        P = np.stack([(xi / delta) ** q for q in range(m)], axis=-1)
        A0 = np.einsum("j,jq,jr->qr", w[0], P[0], P[0])
        b4 = np.array([0.0, 0.0, 0.0, 0.0, 24.0 / delta ** 4])
        a4 = np.linalg.solve(A0, b4)
        # PD function g4(xi_0j) * V_j
        g4_row = (P[0] @ a4) * w[0]
        # Construct circulant matrix L_mat for D^4
        L_mat = np.zeros((N, N))
        for i in range(N):
            L_mat[i] = np.roll(g4_row, i)
        # Symmetrize (exact up to ~1e-15 since kernel is even)
        assert np.max(np.abs(L_mat - L_mat.T)) / np.max(np.abs(L_mat)) < 1e-12
        L_mat = 0.5 * (L_mat + L_mat.T)
        eigvals = np.linalg.eigvalsh(L_mat)
        lam_max = np.max(eigvals)
        lam_min = np.min(eigvals)
        row_sum = np.max(np.sum(np.abs(L_mat), axis=1))
        assert lam_min > -1e-8, f"Expected PSD D^4, got min eig {lam_min}"
        assert lam_max <= row_sum + 1e-10, "Gershgorin bound violated"
        dt_crit = 2.0 / (kappa * np.sqrt(lam_max))
        dt_suff = 2.0 / (kappa * np.sqrt(row_sum))
        dt_crit_list.append(dt_crit)
        delta_list.append(delta)
        print(
            f"  1D Beam N={N:3d}, delta={delta:.4f}: "
            f"lam_max={lam_max:.3e}, row_sum={row_sum:.3e}, "
            f"dt_crit={dt_crit:.3e}, dt_suff(L1)={dt_suff:.3e}"
        )

        # Verify exact discrete energy conservation & stability for dt = 0.95 * dt_crit
        dt = 0.95 * dt_crit
        u_prev = np.sin(2.0 * np.pi * idx * dx) + 0.2 * np.cos(6.0 * np.pi * idx * dx)
        u_curr = u_prev.copy()
        E0 = np.dot(u_curr - u_prev, u_curr - u_prev) + (dt * kappa) ** 2 * np.dot(
            u_curr, L_mat @ u_prev
        )
        max_E_drift = 0.0
        for _ in range(300):
            u_next = 2.0 * u_curr - u_prev - (dt * kappa) ** 2 * (L_mat @ u_curr)
            u_prev, u_curr = u_curr, u_next
            En = np.dot(u_curr - u_prev, u_curr - u_prev) + (dt * kappa) ** 2 * np.dot(
                u_curr, L_mat @ u_prev
            )
            max_E_drift = max(max_E_drift, abs(En - E0) / max(abs(E0), 1e-30))
        assert max_E_drift < 1e-11, f"Discrete energy drift too large: {max_E_drift}"

        # Verify instability for dt = 1.05 * dt_crit
        dt_bad = 1.05 * dt_crit
        u_prev = np.random.default_rng(0).standard_normal(N)
        u_curr = u_prev.copy()
        for _ in range(80):
            u_next = 2.0 * u_curr - u_prev - (dt_bad * kappa) ** 2 * (L_mat @ u_curr)
            u_prev, u_curr = u_curr, u_next
        assert np.linalg.norm(u_curr) > 1e3 * np.linalg.norm(u_prev - u_prev + 1.0) or np.linalg.norm(u_curr) > 1e4

    # Check O(delta^2) scaling ratio: when delta halves, dt_crit should drop by ~4x
    ratio_1 = dt_crit_list[0] / dt_crit_list[1]
    ratio_2 = dt_crit_list[1] / dt_crit_list[2]
    print(f"  dt_crit scaling ratios (expect ~4.0 for O(delta^2)): {ratio_1:.3f}, {ratio_2:.3f}")
    assert 3.5 < ratio_1 < 4.5 and 3.5 < ratio_2 < 4.5

    # 1b. 2D Kirchhoff-Love plate biharmonic operator Delta^2 = D_xxxx + 2 D_xxyy + D_yyyy
    # Tensor-product periodic 1D D^2 and D^4 on M x M grid
    M = 16
    dx = 1.0 / M
    delta = 4.01 * dx
    idx = np.arange(M)
    didx = (idx[None, :] - idx[:, None] + M // 2) % M - M // 2
    xi = didx * dx
    w = np.where(np.abs(xi) <= delta, np.exp(-4.0 * (xi / delta) ** 2), 0.0) * dx
    P = np.stack([(xi / delta) ** q for q in range(5)], axis=-1)
    A0 = np.einsum("j,jq,jr->qr", w[0], P[0], P[0])
    g2 = (P[0] @ np.linalg.solve(A0, np.array([0, 0, 2.0 / delta ** 2, 0, 0]))) * w[0]
    g4 = (P[0] @ np.linalg.solve(A0, np.array([0, 0, 0, 0, 24.0 / delta ** 4]))) * w[0]
    D2 = np.array([np.roll(g2, i) for i in range(M)])
    D4 = np.array([np.roll(g4, i) for i in range(M)])
    I_M = np.eye(M)
    L_plate = np.kron(D4, I_M) + 2.0 * np.kron(D2, D2) + np.kron(I_M, D4)
    L_plate = 0.5 * (L_plate + L_plate.T)
    lam_plate_max = np.max(np.linalg.eigvalsh(L_plate))
    N40 = np.sum(np.abs(g4))
    N22 = np.sum(np.abs(g2)) ** 2
    N04 = np.sum(np.abs(g4))
    plate_bound = N40 + 2.0 * N22 + N04
    assert lam_plate_max <= plate_bound + 1e-8
    dt_plate_suff = 2.0 / (kappa * np.sqrt(plate_bound))
    print(
        f"  2D Plate ({M}x{M}): lam_max(Delta^2)={lam_plate_max:.3e} <= "
        f"N40+2N22+N04={plate_bound:.3e}, dt_suff={dt_plate_suff:.3e}"
    )


def test_shape_matrix_conditioning():
    """Verify shape-matrix condition number bounds near boundaries, corners, and crack tips."""
    print("\n=== [Test 2] Shape-Matrix Conditioning Near Boundaries & Crack Tips ===")
    # 2a. 2D boundary & corner truncation
    nx, ny = 15, 15
    pts, dx, delta, w, P, A, exps = build_2d_pddo_shape_matrices(nx, ny, delta_factor=3.51, order=2)

    def idx2d(ix, iy):
        return ix * ny + iy

    i_int = idx2d(nx // 2, ny // 2)
    i_edge = idx2d(0, ny // 2)
    i_corner = idx2d(0, 0)

    for label, idx in [("Interior", i_int), ("Boundary edge", i_edge), ("Corner", i_corner)]:
        eigs = np.linalg.eigvalsh(A[idx])
        tr = np.trace(A[idx])
        cond = eigs[-1] / eigs[0]
        assert eigs[-1] <= tr + 1e-12, "Trace upper bound violated"
        print(
            f"  2D {label:14s}: lam_min={eigs[0]:.4e}, lam_max={eigs[-1]:.4e} "
            f"(<= tr={tr:.4e}), kappa={cond:.2f}"
        )

    # 2b. Verify Weyl truncation bound: comparing interior node vs partial truncation
    # Drop 2 boundary-side neighbors of i_int (small truncation deficit < lam_min)
    eigs_int = np.linalg.eigvalsh(A[i_int])
    lam_min_int, lam_max_int = eigs_int[0], eigs_int[-1]
    neighbors = [j for j in range(pts.shape[0]) if w[i_int, j] > 0 and j != i_int]
    # Pick the single outermost neighbor (smallest energy contribution) so beta < lam_min_int
    neighbors.sort(key=lambda j: w[i_int, j] * np.dot(P[i_int, j], P[i_int, j]))
    dropped = neighbors[:1]
    beta_trunc = sum(w[i_int, j] * np.dot(P[i_int, j], P[i_int, j]) for j in dropped)
    A_trunc = A[i_int] - sum(w[i_int, j] * np.outer(P[i_int, j], P[i_int, j]) for j in dropped)
    eigs_trunc = np.linalg.eigvalsh(A_trunc)
    assert beta_trunc < lam_min_int
    assert eigs_trunc[0] >= lam_min_int - beta_trunc - 1e-12
    assert eigs_trunc[-1] <= lam_max_int + 1e-12
    cond_actual = eigs_trunc[-1] / eigs_trunc[0]
    cond_bound = lam_max_int / (lam_min_int - beta_trunc)
    assert cond_actual <= cond_bound + 1e-12
    print(
        f"  Truncation check (1 outer pt): beta={beta_trunc:.4e} < lam_min={lam_min_int:.4e}, "
        f"actual kappa={cond_actual:.2f} <= bound={cond_bound:.2f}"
    )

    # 2c. Crack-tip conditioning degradation: progressively break bonds on one half-plane
    right_neighbors = [j for j in neighbors if pts[j, 0] > pts[i_int, 0] + 1e-12]
    print(f"  Crack-tip progressive bond breaking (interior node, {len(right_neighbors)} right-side bonds):")
    for k in [1, 2, 4, 6, len(right_neighbors)]:
        broken = right_neighbors[:k]
        beta = sum(w[i_int, j] * np.dot(P[i_int, j], P[i_int, j]) for j in broken)
        A_dmg = A[i_int] - sum(w[i_int, j] * np.outer(P[i_int, j], P[i_int, j]) for j in broken)
        eigs_dmg = np.linalg.eigvalsh(A_dmg)
        cond_dmg = eigs_dmg[-1] / eigs_dmg[0]
        weyl_lb = lam_min_int - beta
        assert eigs_dmg[0] >= weyl_lb - 1e-12
        bound_str = f"{lam_max_int / weyl_lb:.2f}" if weyl_lb > 0 else "N/A (beta >= lam_min)"
        print(
            f"    k={k:2d} broken: beta/lam_min={beta / lam_min_int:5.2f}, "
            f"lam_min_dmg={eigs_dmg[0]:.4e} (>= {weyl_lb:.4e}), "
            f"kappa={cond_dmg:.2f} (bound: {bound_str})"
        )


def test_woodbury_perturbation_and_rounding():
    """Verify exact Woodbury perturbation bound & quantify float64 rounding drift over accumulated breaks."""
    print("\n=== [Test 3] Woodbury Perturbation Bound & Floating-Point Rounding Drift ===")
    # 3a. Small-perturbation regime (beta < lam_min) verifying the Lean bound ||A_dmg^-1 - A^-1||_2 <= beta/(lam*(lam-beta))
    x2, dx2, delta2, w2, P2, A2 = build_1d_pddo_system(N=101, delta_factor=6.01, order=2)
    i2 = 50
    A2_0 = A2[i2]
    A2_0_inv = np.linalg.inv(A2_0)
    lam_min2 = np.linalg.eigvalsh(A2_0)[0]
    nb2 = [j for j in range(len(x2)) if w2[i2, j] > 0 and j != i2]
    nb2.sort(key=lambda j: w2[i2, j] * np.dot(P2[i2, j], P2[i2, j]))
    checked_small = 0
    for k in range(1, 5):
        brk = nb2[:k]
        beta2 = sum(w2[i2, j] * np.dot(P2[i2, j], P2[i2, j]) for j in brk)
        if beta2 < lam_min2:
            A2_dmg = A2_0 - sum(w2[i2, j] * np.outer(P2[i2, j], P2[i2, j]) for j in brk)
            pert2 = np.linalg.norm(np.linalg.inv(A2_dmg) - A2_0_inv, ord=2)
            bound2 = beta2 / (lam_min2 * (lam_min2 - beta2))
            assert pert2 <= bound2 + 1e-12
            checked_small += 1
            print(
                f"  [Small-pert order-2] k={k}: beta/lam_min={beta2/lam_min2:.4f}, "
                f"||A_dmg^-1 - A^-1||_2={pert2:.3e} <= bound={bound2:.3e}"
            )
    assert checked_small >= 2, "Expected at least 2 small-perturbation cases with beta < lam_min"

    # 3b. Use a 1D order-3 (m=4) PDDO system to test severe accumulated breaks & float64 drift
    x, dx, delta, w, P, A = build_1d_pddo_system(N=101, delta_factor=5.01, order=3)
    i = 50
    A0 = A[i]
    A0_inv = np.linalg.inv(A0)
    eigs0 = np.linalg.eigvalsh(A0)
    lam_min0 = eigs0[0]

    # Collect active neighbors and order them from outer (smallest weight) to inner
    neighbors = [j for j in range(len(x)) if w[i, j] > 0 and j != i]
    neighbors.sort(key=lambda j: abs(x[j] - x[i]), reverse=True)

    # Track sequential rank-1 Sherman-Morrison updates vs single-shot Woodbury vs direct inversion
    Ainv_seq = A0_inv.copy()
    broken_so_far = []
    print(f"  1D order-3 node i={i}: {len(neighbors)} active bonds, lam_min={lam_min0:.4e}, kappa0={eigs0[-1]/lam_min0:.2f}")
    print("  k | beta/lam_min | ||A_dmg^-1 - A^-1||_2 <= bound      | seq_SM drift | 1shot_WB drift | cap cond")
    for k, j_new in enumerate(neighbors[:8], start=1):
        broken_so_far.append(j_new)
        # Sequential rank-1 Sherman-Morrison update: A_new = A_old - d * p p^T
        p = P[i, j_new]
        d = w[i, j_new]
        Ap = Ainv_seq @ p
        denom = 1.0 - d * np.dot(p, Ap)
        Ainv_seq = Ainv_seq + (d / denom) * np.outer(Ap, Ap)

        # Single-shot rank-k Woodbury from A0_inv
        U = P[i, broken_so_far, :].T  # (m, k)
        C = np.diag([-w[i, j] for j in broken_so_far])
        cap = np.eye(k) + C @ (U.T @ A0_inv @ U)
        Ainv_wb = A0_inv - A0_inv @ U @ np.linalg.solve(cap, C @ U.T @ A0_inv)

        # Direct recomputation
        A_dmg = A0 - sum(w[i, j] * np.outer(P[i, j], P[i, j]) for j in broken_so_far)
        Ainv_dir = np.linalg.inv(A_dmg)

        # Exact perturbation norm and Lean-proved bound
        beta = sum(w[i, j] * np.dot(P[i, j], P[i, j]) for j in broken_so_far)
        pert_norm = np.linalg.norm(Ainv_dir - A0_inv, ord=2)
        if beta < lam_min0:
            pert_bound = beta / (lam_min0 * (lam_min0 - beta))
            assert pert_norm <= pert_bound + 1e-12, f"Perturbation bound violated: {pert_norm} > {pert_bound}"
            bound_str = f"{pert_bound:10.3e}"
        else:
            bound_str = "   N/A    "

        # Floating-point rounding drift vs direct inversion (relative 2-norm)
        drift_seq = np.linalg.norm(Ainv_seq - Ainv_dir, ord=2) / np.linalg.norm(Ainv_dir, ord=2)
        drift_wb = np.linalg.norm(Ainv_wb - Ainv_dir, ord=2) / np.linalg.norm(Ainv_dir, ord=2)
        cap_cond = np.linalg.cond(cap)
        print(
            f"  {k:1d} | {beta / lam_min0:12.4f} | {pert_norm:10.3e} <= {bound_str} | "
            f"{drift_seq:12.3e} | {drift_wb:14.3e} | {cap_cond:8.2f}"
        )

    # Stress-test severe near-singular accumulation (order 4, breaking half-plane bonds)
    x4, dx4, delta4, w4, P4, A4 = build_1d_pddo_system(N=101, delta_factor=5.01, order=4)
    A0_4 = A4[50]
    Ainv_seq4 = np.linalg.inv(A0_4)
    Ainv0_4 = Ainv_seq4.copy()
    right_bonds = [j for j in range(51, len(x4)) if w4[50, j] > 0]
    for j in right_bonds:
        p = P4[50, j]
        d = w4[50, j]
        Ap = Ainv_seq4 @ p
        Ainv_seq4 = Ainv_seq4 + (d / (1.0 - d * np.dot(p, Ap))) * np.outer(Ap, Ap)
    U4 = P4[50, right_bonds, :].T
    C4 = np.diag([-w4[50, j] for j in right_bonds])
    cap4 = np.eye(len(right_bonds)) + C4 @ (U4.T @ Ainv0_4 @ U4)
    Ainv_wb4 = Ainv0_4 - Ainv0_4 @ U4 @ np.linalg.solve(cap4, C4 @ U4.T @ Ainv0_4)
    A_dmg4 = A0_4 - sum(w4[50, j] * np.outer(P4[50, j], P4[50, j]) for j in right_bonds)
    Ainv_dir4 = np.linalg.inv(A_dmg4)
    drift_seq4 = np.linalg.norm(Ainv_seq4 - Ainv_dir4, ord=2) / np.linalg.norm(Ainv_dir4, ord=2)
    drift_wb4 = np.linalg.norm(Ainv_wb4 - Ainv_dir4, ord=2) / np.linalg.norm(Ainv_dir4, ord=2)
    print(
        f"\n  [Stress test] 1D order-4 half-plane crack ({len(right_bonds)} bonds broken): "
        f"kappa(A_dmg)={np.linalg.cond(A_dmg4):.2e}, kappa(cap)={np.linalg.cond(cap4):.2e}"
    )
    print(f"    Sequential SM float64 rel drift  = {drift_seq4:.3e}")
    print(f"    Single-shot WB float64 rel drift = {drift_wb4:.3e}")
    # Both stay well-behaved relative to kappa(A_dmg) * eps_mach
    assert drift_seq4 < 1e-7 and drift_wb4 < 1e-7


if __name__ == "__main__":
    test_fourth_order_cfl()
    test_shape_matrix_conditioning()
    test_woodbury_perturbation_and_rounding()
    print("\nALL NUMERICAL VERIFICATION CHECKS PASSED!")
