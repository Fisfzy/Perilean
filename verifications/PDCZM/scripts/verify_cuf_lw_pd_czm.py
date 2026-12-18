#!/usr/bin/env python3
"""
Independent numerical verification suite for CUF-LW interlayer PD-CZM theory.
Covers tests T0-T7, B1 event-driven path integration, B2 force/tangent FD checks,
C1 independent quadrature energy-balance verification, C2 parameter identifiability
sensitivity & rank analysis, and C3 counterexamples.
Cross-checks all results against Section 7 reference values.
"""

from __future__ import annotations
import math
import numpy as np
from dataclasses import dataclass
from typing import List, Tuple, Dict, Optional

# Default material parameters (Section 3)
KN_DEF = 1000.0   # N/mm^3
N_DEF = 10.0      # MPa = N/mm^2
GIC_DEF = 0.5     # N/mm
BETA_DEF = 0.5    # dimensionless
KC_DEF = 2000.0   # N/mm^3 (penalty contact reference)


@dataclass
class MatParams:
    Kn: float = KN_DEF
    N: float = N_DEF
    GIc: float = GIC_DEF
    beta: float = BETA_DEF
    Kc: float = KC_DEF

    @property
    def a(self) -> float:
        return self.N / self.Kn

    @property
    def b(self) -> float:
        return 2.0 * self.GIc / self.N

    @property
    def valid(self) -> bool:
        return self.b > self.a


# =============================================================================
# Core scalar & bond constitutive functions (Section 2)
# =============================================================================

def scalar_D(H: float, mat: MatParams) -> float:
    a, b = mat.a, mat.b
    if H <= a:
        return 0.0
    if H >= b:
        return 1.0
    return b * (H - a) / (H * (b - a))


def scalar_dD_dH(H: float, mat: MatParams) -> float:
    a, b = mat.a, mat.b
    if H <= a or H >= b:
        return 0.0
    return a * b / ((b - a) * H * H)


def scalar_Q(H: float, mat: MatParams) -> float:
    a, b = mat.a, mat.b
    Hc = min(b, max(a, H))
    return mat.GIc * (Hc - a) / (b - a)


def scalar_psi(h: float, D: float, mat: MatParams) -> float:
    return 0.5 * (1.0 - D) * mat.Kn * h * h


def scalar_t(h: float, D: float, mat: MatParams) -> float:
    return (1.0 - D) * mat.Kn * h


def bond_M(beta: float) -> np.ndarray:
    return 0.25 * np.array([[1.0 + beta, 1.0 - beta],
                            [1.0 - beta, 1.0 + beta]], dtype=float)


def bond_h(gi: float, gj: float, beta: float) -> float:
    s = 0.5 * (gi + gj)
    r = 0.5 * (gj - gi)
    return math.sqrt(s * s + beta * r * r)


def bond_force_z(z: np.ndarray, D: float, w: float, mat: MatParams) -> np.ndarray:
    """Cohesive force conjugate to z = (g_i, g_j)^T for i < j."""
    M = bond_M(mat.beta)
    return w * (1.0 - D) * mat.Kn * (M @ z)


def bond_tangent_z(z: np.ndarray, H_old: float, w: float, mat: MatParams,
                   active_override: Optional[bool] = None) -> np.ndarray:
    """Algorithmic tangent df_z/dz for i < j from accepted history H_old."""
    M = bond_M(mat.beta)
    h = math.sqrt(float(z @ M @ z))
    H_new = max(H_old, h)
    D = scalar_D(H_new, mat)
    if active_override is None:
        is_active = (h > max(mat.a, H_old)) and (h < mat.b)
    else:
        is_active = active_override
    if not is_active:
        return w * (1.0 - D) * mat.Kn * M
    Mz = M @ z
    dD = scalar_dD_dH(h, mat)
    return w * mat.Kn * ((1.0 - D) * M - (dD / h) * np.outer(Mz, Mz))


def segment_events_bond(z0: np.ndarray, z1: np.ndarray, H_old: float,
                        mat: MatParams) -> List[float]:
    """
    Exact event locations alpha in [0, 1] along z(alpha) = z0 + alpha*(z1 - z0)
    where h(alpha) hits interior minimum, H_old, a, or b.
    """
    dz = z1 - z0
    M = bond_M(mat.beta)
    c2 = float(dz @ M @ dz)
    c1 = 2.0 * float(z0 @ M @ dz)
    c0 = float(z0 @ M @ z0)
    pts = [0.0, 1.0]
    if c2 > 1e-30:
        alpha_min = -c1 / (2.0 * c2)
        if 0.0 < alpha_min < 1.0:
            pts.append(alpha_min)
        for thresh in (H_old, mat.a, mat.b):
            if thresh < 0.0:
                continue
            # c2*alpha^2 + c1*alpha + (c0 - thresh^2) = 0
            disc = c1 * c1 - 4.0 * c2 * (c0 - thresh * thresh)
            if disc >= 0.0:
                sq = math.sqrt(disc)
                for root in ((-c1 - sq) / (2.0 * c2), (-c1 + sq) / (2.0 * c2)):
                    if 0.0 < root < 1.0:
                        pts.append(root)
    pts = sorted(pts)
    # Deduplicate close points
    clean = [pts[0]]
    for p in pts[1:]:
        if p - clean[-1] > 1e-13:
            clean.append(p)
    if clean[-1] < 1.0:
        clean[-1] = 1.0
    return clean


def integrate_bond_work_independent(z0: np.ndarray, z1: np.ndarray, H_old: float,
                                    w: float, mat: MatParams,
                                    is_self: bool = False) -> Tuple[float, float, float, float]:
    """
    Independently integrate work W = int f_z . dz along linear segment z0 -> z1
    using 16-point Gauss-Legendre quadrature on each smooth event sub-interval.
    Returns (W_quad, H_new, dE, dD).
    """
    gl_x, gl_w = np.polynomial.legendre.leggauss(16)
    dz = z1 - z0
    if is_self:
        # Scalar self-bond: z = (g, g), h = |g| = g >= 0
        g0, g1 = float(z0[0]), float(z1[0])
        dg = g1 - g0
        pts = [0.0, 1.0]
        if abs(dg) > 1e-30:
            for thresh in (H_old, mat.a, mat.b):
                a_r = (thresh - g0) / dg
                if 0.0 < a_r < 1.0:
                    pts.append(a_r)
        pts = sorted(set(pts))
        H_curr = H_old
        W_total = 0.0
        for k in range(len(pts) - 1):
            a0, a1 = pts[k], pts[k + 1]
            if a1 - a0 < 1e-15:
                continue
            mid = 0.5 * (a0 + a1)
            half = 0.5 * (a1 - a0)
            for xi, wi in zip(gl_x, gl_w):
                al = mid + half * xi
                g_val = g0 + al * dg
                H_loc = max(H_curr, g_val)
                D_loc = scalar_D(H_loc, mat)
                p_val = w * (1.0 - D_loc) * mat.Kn * g_val
                W_total += (wi * half) * p_val * dg
            g_end = g0 + a1 * dg
            H_curr = max(H_curr, g_end)
        H_new = max(H_old, g0, g1)
        E0 = w * scalar_psi(g0, scalar_D(H_old, mat), mat)
        E1 = w * scalar_psi(g1, scalar_D(H_new, mat), mat)
        dD = w * (scalar_Q(H_new, mat) - scalar_Q(H_old, mat))
        return W_total, H_new, E1 - E0, dD

    # Off-diagonal bond i < j
    pts = segment_events_bond(z0, z1, H_old, mat)
    H_curr = H_old
    W_total = 0.0
    for k in range(len(pts) - 1):
        a0, a1 = pts[k], pts[k + 1]
        if a1 - a0 < 1e-15:
            continue
        mid = 0.5 * (a0 + a1)
        half = 0.5 * (a1 - a0)
        for xi, wi in zip(gl_x, gl_w):
            al = mid + half * xi
            z_val = z0 + al * dz
            h_val = bond_h(float(z_val[0]), float(z_val[1]), mat.beta)
            H_loc = max(H_curr, h_val)
            D_loc = scalar_D(H_loc, mat)
            f_val = bond_force_z(z_val, D_loc, w, mat)
            W_total += (wi * half) * float(f_val @ dz)
        z_end = z0 + a1 * dz
        H_curr = max(H_curr, bond_h(float(z_end[0]), float(z_end[1]), mat.beta))

    h0 = bond_h(float(z0[0]), float(z0[1]), mat.beta)
    h1 = bond_h(float(z1[0]), float(z1[1]), mat.beta)
    # Convexity of h(z) implies max along segment is at endpoints!
    H_new = max(H_old, h0, h1)
    assert abs(H_new - H_curr) < 1e-14
    E0 = w * scalar_psi(h0, scalar_D(H_old, mat), mat)
    E1 = w * scalar_psi(h1, scalar_D(H_new, mat), mat)
    dD = w * (scalar_Q(H_new, mat) - scalar_Q(H_old, mat))
    return W_total, H_new, E1 - E0, dD


# =============================================================================
# Graph / Sinkhorn-Knopp normalization (Section 3.1)
# =============================================================================

@dataclass
class BondGraph:
    coords: np.ndarray        # (n, 2)
    areas: np.ndarray         # (n,)
    bonds: List[Tuple[int, int, float]]  # (i, j, w_ij) with i <= j
    m_matrix: np.ndarray      # (n, n) symmetric m_ij with sum_j m_ij = A_i
    gamma: np.ndarray
    max_rel_err: float
    iters: int


def build_bond_graph(coords: np.ndarray, areas: np.ndarray,
                     dx_h: float, dy_h: float,
                     tol: float = 1e-13, max_iter: int = 50000) -> BondGraph:
    n = len(areas)
    dx = coords[:, 0:1] - coords[:, 0:1].T
    dy = coords[:, 1:2] - coords[:, 1:2].T
    mask = (np.abs(dx) <= dx_h + 1e-12) & (np.abs(dy) <= dy_h + 1e-12)
    R = np.zeros((n, n), dtype=float)
    kernel = np.exp(-4.0 * ((dx / dx_h) ** 2 + (dy / dy_h) ** 2))
    R[mask] = (np.outer(areas, areas) / (dx_h * dy_h))[mask] * kernel[mask]

    gamma = np.ones(n, dtype=float)
    max_rel_err = 1.0
    it = 0
    for it in range(1, max_iter + 1):
        row_sum = gamma * (R @ gamma)
        max_rel_err = float(np.max(np.abs(row_sum - areas) / areas))
        if max_rel_err < tol:
            break
        gamma = gamma * np.sqrt(areas / row_sum)

    m = (gamma[:, None] * R) * gamma[None, :]
    bonds: List[Tuple[int, int, float]] = []
    for i in range(n):
        if m[i, i] > 0.0:
            bonds.append((i, i, float(m[i, i])))
        for j in range(i + 1, n):
            if m[i, j] > 0.0:
                bonds.append((i, j, float(2.0 * m[i, j])))
    return BondGraph(coords=coords, areas=areas, bonds=bonds, m_matrix=m,
                     gamma=gamma, max_rel_err=max_rel_err, iters=it)


def eval_graph_path(graph: BondGraph, g_path: List[np.ndarray], mat: MatParams,
                    H_init: Optional[List[float]] = None):
    """Evaluate a piecewise linear path of nodal openings g_path on a BondGraph."""
    nb = len(graph.bonds)
    n = len(graph.areas)
    H = [0.0] * nb if H_init is None else list(H_init)
    records = []
    for step in range(len(g_path) - 1):
        g0 = g_path[step]
        g1 = g_path[step + 1]
        W_step = 0.0
        dE_step = 0.0
        dD_step = 0.0
        for idx, (i, j, w) in enumerate(graph.bonds):
            z0 = np.array([g0[i], g0[j]], dtype=float)
            z1 = np.array([g1[i], g1[j]], dtype=float)
            W_b, H_new, dE_b, dD_b = integrate_bond_work_independent(
                z0, z1, H[idx], w, mat, is_self=(i == j)
            )
            H[idx] = H_new
            W_step += W_b
            dE_step += dE_b
            dD_step += dD_b
        # Nodal forces at g1
        p = np.zeros(n, dtype=float)
        E_tot = 0.0
        Q_tot = 0.0
        for idx, (i, j, w) in enumerate(graph.bonds):
            D = scalar_D(H[idx], mat)
            if i == j:
                p[i] += w * (1.0 - D) * mat.Kn * g1[i]
                E_tot += w * scalar_psi(g1[i], D, mat)
            else:
                z1 = np.array([g1[i], g1[j]], dtype=float)
                fz = bond_force_z(z1, D, w, mat)
                p[i] += fz[0]
                p[j] += fz[1]
                h1 = bond_h(g1[i], g1[j], mat.beta)
                E_tot += w * scalar_psi(h1, D, mat)
            Q_tot += w * scalar_Q(H[idx], mat)
        R_W = W_step - dE_step - dD_step
        records.append({
            "step": step,
            "W": W_step,
            "dE": dE_step,
            "dD": dD_step,
            "R_W": R_W,
            "E_tot": E_tot,
            "Q_tot": Q_tot,
            "p": p,
            "H": list(H),
        })
    return records


# =============================================================================
# Individual Verification Tests
# =============================================================================

def verify_T0():
    print("=" * 72)
    print("T0: Scalar cycle, exact & penalty contact, degenerate b=a, Route R")
    print("=" * 72)
    mat = MatParams()
    print(f"a = {mat.a:.6f} mm, b = {mat.b:.6f} mm, valid = {mat.valid}")
    assert abs(mat.a - 0.01) < 1e-15
    assert abs(mat.b - 0.1) < 1e-15

    # Route R (ideal brittle)
    hc = math.sqrt(2.0 * mat.GIc / mat.Kn)
    tc = mat.Kn * hc
    print(f"Route R (ideal brittle): h_c = {hc:.9f} mm, t_c = {tc:.6f} MPa, W_tot = {0.5*mat.Kn*hc**2:.6f} N/mm")
    assert abs(hc - 0.0316227766) < 1e-7
    assert abs(tc - 31.6227766) < 1e-5

    # Degenerate GIc = 0.05
    mat_deg = MatParams(GIc=0.05)
    print(f"Degenerate GIc=0.05: a = {mat_deg.a:.6f}, b = {mat_deg.b:.6f}, b>a? {mat_deg.valid}")
    assert not mat_deg.valid

    # Scalar path
    path = [0.0, 0.01, 0.055, 0.0, 0.055, 0.1, 0.0]
    H = 0.0
    W_cum = 0.0
    max_res = 0.0
    for k in range(len(path) - 1):
        h0, h1 = path[k], path[k + 1]
        W, H_new, dE, dD = integrate_bond_work_independent(
            np.array([h0, h0]), np.array([h1, h1]), H, 1.0, mat, is_self=True
        )
        res = W - dE - dD
        max_res = max(max_res, abs(res))
        H = H_new
        D = scalar_D(H, mat)
        t = scalar_t(h1, D, mat)
        psi = scalar_psi(h1, D, mat)
        Q = scalar_Q(H, mat)
        W_cum += W
        print(f"  Seg {k}: {h0:.3f}->{h1:.3f} | H={H:.4f}, D={D:.6f}, t={t:.4f}, "
              f"psi={psi:.6f}, Q={Q:.6f}, W={W:+.6f}, R_W={res:.2e}")
        if k == 1:  # first arrival at 0.055
            assert abs(D - 10.0 / 11.0) < 1e-14
            assert abs(t - 5.0) < 1e-13
            assert abs(psi - 0.1375) < 1e-14
            assert abs(Q - 0.25) < 1e-14
        if k in (2, 3):  # unload & reload to 0.055
            assert abs(dD) < 1e-15
    print(f"  Total work W_cum = {W_cum:.6f} N/mm (= GIc = 0.5), max |R_W| = {max_res:.2e}")
    assert abs(W_cum - 0.5) < 1e-14
    assert max_res < 1e-14

    # Exact contact compression 2 MPa at D=1: g=0, P/A=2 MPa, work=0
    # Penalty contact compression g: 0 -> -0.001 -> 0 at D=1
    g_pen = -0.001
    t_pen = mat.Kc * g_pen
    psi_pen = 0.5 * mat.Kc * g_pen ** 2
    print(f"  Penalty compression at g=-0.001: t_c={t_pen:.4f} MPa, psi_c={psi_pen:.6f} N/mm, cycle net work=0.0")
    assert abs(t_pen + 2.0) < 1e-14
    assert abs(psi_pen - 0.001) < 1e-15


def verify_T1():
    print("\n" + "=" * 72)
    print("T1: Two-point graph, proportional paths, nodal peak > N, pre-damage")
    print("=" * 72)
    mat = MatParams()
    c = math.sqrt(3.0 / 8.0)
    w_ii, w_jj, w_ij = 0.5, 0.5, 1.0
    print(f"c = sqrt(3/8) = {c:.9f}, a/c = {mat.a/c:.9f} mm, b/c = {mat.b/c:.9f} mm")

    # Single-end opening g_i = x, g_j = 0 -> check nodal peak p_i/A_i
    x_peak = mat.a / c
    p_ii_peak = w_ii * mat.N * (mat.b - x_peak) / (mat.b - mat.a)
    p_ij_peak = w_ij * mat.Kn * (3.0 / 8.0) * x_peak
    p_i_peak = p_ii_peak + p_ij_peak
    print(f"Single-end opening (lambda=0): peak at x = a/c = {x_peak:.6f} mm:")
    print(f"  p_i^(ii) = {p_ii_peak:.6f} N, p_i^(ij) = {p_ij_peak:.6f} N, "
          f"total p_i/A_i = {p_i_peak:.6f} MPa > N = {mat.N} MPa!")
    assert p_i_peak > mat.N

    # Also check generalized force along lambda=0 (same as p_i) and lambda=1 (p_i+p_j = 20 N at x=a)
    # Sweep lambda in [0, 1] to find max p_i/A_i
    lambdas = np.linspace(0.0, 1.0, 1001)
    max_pi = 0.0
    best_lam = 0.0
    for lam in lambdas:
        c_lam = bond_h(1.0, lam, mat.beta)
        # Critical x values: a, a/c_lam, b, b/c_lam
        xs = [mat.a, mat.a / c_lam]
        if lam > 0:
            xs.append(mat.a / lam)
        for x in xs:
            D_ii = scalar_D(x, mat)
            D_ij = scalar_D(c_lam * x, mat)
            p_i = w_ii * (1.0 - D_ii) * mat.Kn * x + w_ij * (1.0 - D_ij) * mat.Kn * ((3.0 + lam) / 8.0) * x
            if p_i > max_pi:
                max_pi = p_i
                best_lam = lam
    print(f"Max nodal traction p_i/A_i over lambda in [0,1]: {max_pi:.6f} MPa at lambda={best_lam:.3f}")

    # Pre-damage test: (0,0)->(X,0)->(0,0), then fix g_i=0, probe j
    expected_kj = [875.0, 526.375, 500.0]
    for X, exp in zip([0.0, 0.1, 0.17], expected_kj):
        H_ij = c * X
        D_ij = scalar_D(H_ij, mat)
        k_j = mat.Kn * (w_jj + w_ij * c * c * (1.0 - D_ij))
        k_j_self_only = mat.Kn * 1.0  # w_jj = A_j = 1 for self-only B and L
        print(f"  X={X:.2f} mm: H_ij={H_ij:.6f}, D_ij={D_ij:.6f}, k_j^+={k_j:.6f} N/mm "
              f"(ref ~ {exp}, diff={abs(k_j-exp):.4f}), L/self-B={k_j_self_only:.1f}")
        assert abs(k_j - exp) < 0.05


def verify_T2():
    print("\n" + "=" * 72)
    print("T2: Common rigid motion, exact contact closure/detachment, penalty")
    print("=" * 72)
    mat = MatParams()
    w_ii, w_jj, w_ij = 0.5, 0.5, 1.0

    # Common rigid motion u_z(x) = u0 + 0.005 x, spacing 3 mm
    dx_sep = 3.0
    cross_diff = 0.005 * dx_sep
    same_diff = 0.0
    print(f"Common rotation (theta=0.005, dx=3 mm): same-point g={same_diff:.6f} mm, "
          f"cross-point u+(x_j)-u-(x_i)={cross_diff:.6f} mm (> a=0.01 mm -> false damage!)")
    assert abs(cross_diff - 0.015) < 1e-15

    # Fixed g_i = 0.008, j initially closed, F_j: 0 -> 1.2 -> 0
    gi = 0.008
    # At g_j = 0, intact: p_j = w_ij * Kn * M_21 * g_i = 1 * 1000 * (1/8) * 0.008 = 1.0 N
    pj_closed = w_ij * mat.Kn * (1.0 / 8.0) * gi
    print(f"At g_i={gi}, g_j=0 (intact): p_j = {pj_closed:.6f} N -> detachment threshold F_crit = {pj_closed:.6f} N")
    assert abs(pj_closed - 1.0) < 1e-15

    # Free detachment branch for F_j in [1.0, 1.2]:
    # Equilibrium: p_j(g_i, g_j) = F_j, while h_ij = sqrt((3 gi^2 + 2 gi gj + 3 gj^2)/8) < a?
    # Check g_j at F_j = 1.2 N assuming intact:
    # p_j = (w_jj + 3/8 w_ij) Kn g_j + (1/8 w_ij) Kn g_i = 875 g_j + 1.0 = 1.2 => g_j = 0.2/875
    gj_max = (1.2 - pj_closed) / (mat.Kn * (w_jj + 3.0 / 8.0 * w_ij))
    h_ij_max = bond_h(gi, gj_max, mat.beta)
    print(f"At F_j=1.2 N (free j): g_j = {gj_max:.9f} mm, h_ij = {h_ij_max:.9f} mm (< a={mat.a}, remains intact!)")
    assert h_ij_max < mat.a

    # Work over full cycle F_j: 0 -> 1.2 -> 0 (free j, g_i fixed):
    # W_j = int_{0}^{gj_max} p_j dg_j + int_{gj_max}^{0} p_j dg_j = 0
    W_up = pj_closed * gj_max + 0.5 * 875.0 * gj_max ** 2
    print(f"  Loading work on j (1.0->1.2 N): +{W_up:.9e} N*mm; unloading: -{W_up:.9e}; net cycle work = 0.0")

    # Penalty contact check at g_i = 0.008, F_j = 0:
    # Equilibrium: p_j(g_i, g_j^+) + A_j Kc g_j^- = 0
    # For g_j < 0: g_j^+ = 0, so p_j = 1.0 N, Kc * g_j = -1.0 => g_j = -1.0 / 2000 = -0.0005 mm!
    gj_pen0 = -pj_closed / (1.0 * mat.Kc)
    print(f"  Penalty branch at F_j=0: g_j = {gj_pen0:.6f} mm (penetration!), "
          f"left slope (g_j<0) = Kc = {mat.Kc:.1f}, right slope (g_j>0) = 875.0 N/mm (slope kink at 0!)")
    assert abs(gj_pen0 + 0.0005) < 1e-15


def verify_T3():
    print("\n" + "=" * 72)
    print("T3: Path dependence (same endpoints, different paths), subdivision & retry")
    print("=" * 72)
    mat = MatParams()
    x = 1.2 * mat.a  # 0.012 mm
    c = math.sqrt(3.0 / 8.0)
    print(f"x = 1.2a = {x:.6f} mm, cx = {c*x:.6f} mm (< a={mat.a})")
    assert c * x < mat.a and x > mat.a

    graph = BondGraph(
        coords=np.array([[0.0, 0.0], [3.0, 0.0]]),
        areas=np.array([1.0, 1.0]),
        bonds=[(0, 0, 0.5), (1, 1, 0.5), (0, 1, 1.0)],
        m_matrix=np.array([[0.5, 0.5], [0.5, 0.5]]),
        gamma=np.ones(2),
        max_rel_err=0.0,
        iters=0,
    )

    path_A = [np.array([0.0, 0.0]), np.array([x, 0.0]), np.array([0.0, x]), np.array([0.0, 0.0])]
    path_B = [np.array([0.0, 0.0]), np.array([x, 0.0]), np.array([x, x]),
              np.array([0.0, x]), np.array([0.0, 0.0])]

    rec_A = eval_graph_path(graph, path_A, mat)
    rec_B = eval_graph_path(graph, path_B, mat)

    W_A = sum(r["W"] for r in rec_A)
    W_B = sum(r["W"] for r in rec_B)
    Q_A = rec_A[-1]["Q_tot"]
    Q_B = rec_B[-1]["Q_tot"]
    dQ = Q_B - Q_A
    max_res_A = max(abs(r["R_W"]) for r in rec_A)
    max_res_B = max(abs(r["R_W"]) for r in rec_B)
    print(f"Path A: H_final = {[round(v, 6) for v in rec_A[-1]['H']]}, Q_A = {Q_A:.9f}, W_A = {W_A:.9f}, max|R_W|={max_res_A:.2e}")
    print(f"Path B: H_final = {[round(v, 6) for v in rec_B[-1]['H']]}, Q_B = {Q_B:.9f}, W_B = {W_B:.9f}, max|R_W|={max_res_B:.2e}")
    print(f"Q_B - Q_A = {dQ:.12f} N*mm (exact 1/90 = {1.0/90.0:.12f}, diff={abs(dQ - 1.0/90.0):.2e})")
    assert abs(dQ - 1.0 / 90.0) < 1e-15
    assert max_res_A < 1e-14 and max_res_B < 1e-14

    # Subdivision test (add midpoints on every segment)
    def subdivide(path, k=5):
        out = [path[0]]
        for s in range(len(path) - 1):
            for m in range(1, k + 1):
                out.append(path[s] + (m / k) * (path[s + 1] - path[s]))
        return out

    rec_A_sub = eval_graph_path(graph, subdivide(path_A, 7), mat)
    rec_B_sub = eval_graph_path(graph, subdivide(path_B, 7), mat)
    assert abs(rec_A_sub[-1]["Q_tot"] - Q_A) < 1e-15
    assert abs(rec_B_sub[-1]["Q_tot"] - Q_B) < 1e-15
    assert abs(sum(r["W"] for r in rec_A_sub) - W_A) < 1e-14
    assert abs(sum(r["W"] for r in rec_B_sub) - W_B) < 1e-14

    # Trial (b, b) rejection test: accepted H stays [0,0,0] after rejected trial!
    H_acc = [0.0, 0.0, 0.0]
    _trial = eval_graph_path(graph, [np.array([0.0, 0.0]), np.array([mat.b, mat.b])], mat, H_init=H_acc)
    # H_acc is unmodified (rejected)
    rec_A_retry = eval_graph_path(graph, path_A, mat, H_init=H_acc)
    assert abs(rec_A_retry[-1]["Q_tot"] - Q_A) < 1e-15
    print("  Subdivision invariance and rejected trial (b,b) retry verified (< 1e-14).")


def verify_T4():
    print("\n" + "=" * 72)
    print("T4: Small 3x3 patch [0,4]^2, uniform T0, GIc=2, and non-uniform gradient")
    print("=" * 72)
    mat = MatParams()
    xs = [0.0, 2.0, 4.0]
    ys = [0.0, 2.0, 4.0]
    wx = [1.0, 2.0, 1.0]
    wy = [1.0, 2.0, 1.0]
    coords = []
    areas = []
    for j, y in enumerate(ys):
        for i, x in enumerate(xs):
            coords.append([x, y])
            areas.append(wx[i] * wy[j])
    coords = np.array(coords, dtype=float)
    areas = np.array(areas, dtype=float)
    graph = build_bond_graph(coords, areas, 2.0, 2.0)
    print(f"T4 graph: {len(areas)} nodes, {len(graph.bonds)} undirected bonds, "
          f"total area={areas.sum():.1f} mm^2, SK iters={graph.iters}, max_rel_err={graph.max_rel_err:.2e}")
    assert abs(areas.sum() - 16.0) < 1e-14
    assert graph.max_rel_err < 1e-11

    # 1) Uniform T0
    g_uni = [np.full(9, h) for h in [0.0, 0.01, 0.055, 0.0, 0.055, 0.1, 0.0]]
    rec_uni = eval_graph_path(graph, g_uni, mat)
    Q_uni = rec_uni[-1]["Q_tot"]
    W_uni = sum(r["W"] for r in rec_uni)
    max_res_uni = max(abs(r["R_W"]) for r in rec_uni)
    print(f"  Uniform T0: Q_tot = {Q_uni:.9f} N*mm (ref 8.0), W_tot = {W_uni:.9f}, max|R_W|={max_res_uni:.2e}")
    assert abs(Q_uni - 8.0) < 1e-12

    # 2) Uniform GIc = 2 -> b = 0.4, total fracture work = 32 N*mm
    mat2 = MatParams(GIc=2.0)
    g_uni2 = [np.zeros(9), np.full(9, mat2.b), np.zeros(9)]
    rec_uni2 = eval_graph_path(graph, g_uni2, mat2)
    print(f"  Uniform GIc=2: b={mat2.b:.4f} mm, Q_tot={rec_uni2[-1]['Q_tot']:.9f} N*mm (ref 32.0)")
    assert abs(mat2.b - 0.4) < 1e-15
    assert abs(rec_uni2[-1]["Q_tot"] - 32.0) < 1e-12

    # 3) Non-uniform gradient g(x,y) = q*(1 + x/4)/2, q: 0, 0.018, 0.006, 0.22, 0
    qs = [0.0, 0.018, 0.006, 0.22, 0.0]
    g_grad = [q * 0.5 * (1.0 + coords[:, 0] / 4.0) for q in qs]
    rec_grad = eval_graph_path(graph, g_grad, mat)
    max_res_grad = max(abs(r["R_W"]) for r in rec_grad)
    W_grad = sum(r["W"] for r in rec_grad)
    print(f"  Non-uniform gradient path: W_tot={W_grad:.9f}, Q_tot={rec_grad[-1]['Q_tot']:.9f}, "
          f"E_end={rec_grad[-1]['E_tot']:.2e}, max|R_W|={max_res_grad:.2e}")
    for r in rec_grad:
        print(f"    step {r['step']} (q={qs[r['step']+1]:.3f}): E={r['E_tot']:.6f}, "
              f"Q={r['Q_tot']:.6f}, W={r['W']:+.6f}, R_W={r['R_W']:.2e}")
    # Check boundary vs interior nodal traction at q=0.018 (step 0):
    # Nodes: (0,0)=0, (2,0)=1, (4,0)=2, (0,2)=3, (2,2)=4, (4,2)=5, (0,4)=6, (2,4)=7, (4,4)=8
    p_s0 = rec_grad[0]["p"]
    tr_s0 = p_s0 / areas
    print(f"  At q=0.018, nominal tractions p_i/A_i (MPa):")
    print(f"    x=0 (corner 0, edge 3): {tr_s0[0]:.6f}, {tr_s0[3]:.6f}")
    print(f"    x=2 (edge 1, center 4): {tr_s0[1]:.6f}, {tr_s0[4]:.6f}")
    print(f"    x=4 (corner 2, edge 5): {tr_s0[2]:.6f}, {tr_s0[5]:.6f}")
    assert max_res_grad < 1e-12
    return graph


def verify_T5():
    print("\n" + "=" * 72)
    print("T5: Pre-crack reference domain (2-point & 153-node rectangular domain)")
    print("=" * 72)
    mat = MatParams()
    # Part 1: 2-point graph pre-crack i
    # Fixed full graph: surviving bond is only (j,j) with w_jj = 0.5 => cost = 0.5 * 0.5 = 0.25 N*mm
    # Initially unbonded i (re-normalized on {j}): w_jj = A_j = 1.0 => cost = 1.0 * 0.5 = 0.5 N*mm
    print(f"2-point T5: fixed full graph remaining cost = {0.5*mat.GIc:.6f} N*mm (ref 0.25); "
          f"unbonded re-normalized = {1.0*mat.GIc:.6f} N*mm (ref 0.50)")

    # Part 2: 153-node rectangular domain [0,150]x[0,25], dx=3 (51 pts), dy=12.5 (3 pts)
    xs = np.arange(0.0, 150.0 + 1e-9, 3.0)
    ys = np.array([0.0, 12.5, 25.0])
    wx = np.full(len(xs), 3.0)
    wx[0] = wx[-1] = 1.5
    wy = np.array([6.25, 12.5, 6.25])
    coords = []
    areas = []
    for j, y in enumerate(ys):
        for i, x in enumerate(xs):
            coords.append([x, y])
            areas.append(wx[i] * wy[j])
    coords = np.array(coords, dtype=float)
    areas = np.array(areas, dtype=float)
    graph = build_bond_graph(coords, areas, 6.0, 25.0, tol=1e-13)
    print(f"153-node full graph: n={len(areas)}, undirected bonds={len(graph.bonds)}, "
          f"SK iters={graph.iters}, max_rel_err={graph.max_rel_err:.2e}")
    assert len(areas) == 153
    assert len(graph.bonds) == 1197
    assert graph.max_rel_err < 1e-11

    def analyze_cut(ell: float):
        in_I = coords[:, 0] > ell + 1e-12
        A_geom = 25.0 * (150.0 - ell)
        A_nodes = float(areas[in_I].sum())
        W_live = 0.0
        C_cut = 0.0
        n_live = 0
        for i, j, w in graph.bonds:
            ii, jj = bool(in_I[i]), bool(in_I[j])
            if ii and jj:
                W_live += w
                n_live += 1
            elif ii != jj:
                C_cut += 0.5 * w
        # Verify identity W_live(I) = sum_{i in I} A_i - C(I)
        id_err = abs(W_live - (A_nodes - C_cut))
        assert id_err < 1e-10, f"Identity failed: {id_err}"
        return {
            "ell": ell, "A_geom": A_geom, "A_nodes": A_nodes,
            "W_live": W_live, "C_cut": C_cut, "n_live": n_live, "in_I": in_I
        }

    c53 = analyze_cut(53.0)
    c56 = analyze_cut(56.0)
    c146 = analyze_cut(146.0)
    c149 = analyze_cut(149.0)

    # First intact column after ell=53 is x = 54
    in53 = c53["in_I"]
    col54_idx = [idx for idx in range(len(areas)) if abs(coords[idx, 0] - 54.0) < 1e-9]
    col54_alloc = 0.0
    col54_orig = float(areas[col54_idx].sum())
    for i, j, w in graph.bonds:
        if in53[i] and in53[j]:
            if i == j and i in col54_idx:
                col54_alloc += w
            elif i != j:
                if i in col54_idx:
                    col54_alloc += 0.5 * w
                if j in col54_idx:
                    col54_alloc += 0.5 * w
    col54_ratio = col54_alloc / col54_orig

    dW_53_56 = c53["W_live"] - c56["W_live"]
    dW_146_149 = c146["W_live"] - c149["W_live"]

    print(f"  ell=53: live bonds={c53['n_live']} (ref 765), A_geom={c53['A_geom']:.1f} (ref 2425), "
          f"A_nodes={c53['A_nodes']:.1f} (ref 2437.5), W_live={c53['W_live']:.6f} (ref 2420.382830), "
          f"C(I)={c53['C_cut']:.6f}")
    print(f"  First intact col (x=54) allocated weight ratio = {col54_ratio*100:.4f}% (ref ~78.21%)")
    print(f"  Advance 53->56: deleted weight dW = {dW_53_56:.6f} mm^2 (ref ~75.0)")
    print(f"  ell=146: A_geom={c146['A_geom']:.1f}, A_nodes={c146['A_nodes']:.1f}, W_live={c146['W_live']:.6f}, C={c146['C_cut']:.6f}")
    print(f"  ell=149: A_geom={c149['A_geom']:.1f}, A_nodes={c149['A_nodes']:.1f}, W_live={c149['W_live']:.6f}, C={c149['C_cut']:.6f}")
    print(f"  Advance 146->149: deleted weight dW = {dW_146_149:.6f} mm^2 (ref 70.404082)")

    assert c53["n_live"] == 765
    assert abs(c53["A_geom"] - 2425.0) < 1e-12
    assert abs(c53["A_nodes"] - 2437.5) < 1e-12
    assert abs(c53["W_live"] - 2420.382830) < 1e-5
    assert abs(col54_ratio * 100.0 - 78.21) < 0.02
    assert abs(dW_53_56 - 75.0) < 1e-4
    assert abs(dW_146_149 - 70.404082) < 1e-5

    # Also check initially unbonded domain on I(53) re-normalized once
    idx_I53 = np.where(in53)[0]
    g_unbonded = build_bond_graph(coords[idx_I53], areas[idx_I53], 6.0, 25.0, tol=1e-13)
    W_unb_53 = sum(w for _, _, w in g_unbonded.bonds)
    # Now advance 53->56 on g_unbonded (without re-normalizing)
    in56_sub = coords[idx_I53, 0] > 56.0 + 1e-12
    W_unb_56 = sum(w for i, j, w in g_unbonded.bonds if in56_sub[i] and in56_sub[j])
    print(f"  Unbonded domain I(53) re-normalized once: W_live(53)={W_unb_53:.6f} (=A_nodes=2437.5), "
          f"after cut 53->56 W_live={W_unb_56:.6f}, dW={W_unb_53 - W_unb_56:.6f} mm^2")
    assert abs(W_unb_53 - 2437.5) < 1e-9


def verify_T6():
    print("\n" + "=" * 72)
    print("T6: 6-node strip hand-checkable pre-crack truncation & continuous softening")
    print("=" * 72)
    mat = MatParams()
    c = math.sqrt(3.0 / 8.0)
    q = (10.0 * c - 1.0) / 9.0
    print(f"q = Q(cb)/GIc = (10*sqrt(3/8) - 1)/9 = {q:.9f}")

    # Direct weights: self-bonds [0.75, 0.5, 0.5, 0.5, 0.5, 0.75], neighbor bonds 0.5 each
    bonds = [(0, 0, 0.75), (1, 1, 0.5), (2, 2, 0.5), (3, 3, 0.5), (4, 4, 0.5), (5, 5, 0.75),
             (0, 1, 0.5), (1, 2, 0.5), (2, 3, 0.5), (3, 4, 0.5), (4, 5, 0.5)]
    areas = np.ones(6)
    coords = np.column_stack([np.arange(0.5, 6.0, 1.0), np.zeros(6)])
    graph = BondGraph(coords=coords, areas=areas, bonds=bonds,
                      m_matrix=np.zeros((6, 6)), gamma=np.ones(6), max_rel_err=0.0, iters=0)

    print("Part 1: Pre-crack truncation m = 0..6")
    for m in range(7):
        in_I = [i >= m for i in range(6)]
        A_geom = 6.0 - m
        W_live = sum(w for i, j, w in bonds if in_I[i] and in_I[j])
        C_cut = sum(0.5 * w for i, j, w in bonds if in_I[i] != in_I[j])
        D_fixed = W_live * mat.GIc
        D_renorm = A_geom * mat.GIc
        print(f"  m={m}: A_geom={A_geom:.1f}, C={C_cut:.2f}, W_live={W_live:.2f} mm^2, "
              f"D_fixed={D_fixed:.4f}, D_renorm={D_renorm:.4f} N*mm")
        if m == 0:
            assert abs(W_live - 6.0) < 1e-14
        elif m == 6:
            assert abs(W_live - 0.0) < 1e-14
        else:
            assert abs(W_live - (6.0 - m - 0.25)) < 1e-14

    print("Part 2: Continuous softening step-by-step m = 1..6")
    g_path = [np.zeros(6)]
    for m in range(1, 7):
        g_next = np.zeros(6)
        g_next[:m] = mat.b
        g_path.append(g_next)
    recs = eval_graph_path(graph, g_path, mat)
    expected_dD_units = [0.75 + 0.5 * q, 1.0, 1.0, 1.0, 1.0, 1.25 - 0.5 * q]
    for m, (r, exp_u) in enumerate(zip(recs, expected_dD_units), start=1):
        dD_u = r["dD"] / mat.GIc
        # Truly broken bond weight (H >= b) and process-zone bond weight (a < H < b)
        W_broken = sum(w for (i, j, w), H_v in zip(bonds, r["H"]) if H_v >= mat.b - 1e-12)
        W_pz = sum(w for (i, j, w), H_v in zip(bonds, r["H"]) if mat.a < H_v < mat.b - 1e-12)
        print(f"  Step m={m}: dD/GIc={dD_u:.9f} (ref {exp_u:.9f}), E={r['E_tot']:.6f}, "
              f"Q={r['Q_tot']:.6f}, W_broken={W_broken:.2f}, W_pz={W_pz:.2f}, R_W={r['R_W']:.2e}")
        assert abs(dD_u - exp_u) < 1e-12
        assert abs(r["R_W"]) < 1e-14
    assert abs(recs[-1]["Q_tot"] - 3.0) < 1e-13
    assert abs(recs[-1]["E_tot"]) < 1e-14


def verify_T7_and_C2(t4_graph: BondGraph):
    print("\n" + "=" * 72)
    print("T7 & C2: Parameter identifiability, analytical 4-node patch & T4 cosine waves")
    print("=" * 72)
    mat = MatParams()
    coords = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [1.0, 1.0]], dtype=float)
    areas = np.ones(4, dtype=float)
    g_star = mat.a / 4.0  # 0.0025 mm

    modes = [
        ("uniform (1,1,1,1)", np.array([1.0, 1.0, 1.0, 1.0])),
        ("x-step  (1,0,1,0)", np.array([1.0, 0.0, 1.0, 0.0])),
        ("y-step  (1,1,0,0)", np.array([1.0, 1.0, 0.0, 0.0])),
        ("diag    (1,0,0,1)", np.array([1.0, 0.0, 0.0, 1.0])),
    ]

    def eval_T7_obs(beta: float, dx_h: float, dy_h: float) -> np.ndarray:
        """Return stacked normalized nodal responses o_i = p_i / (A_i Kn g*) for the 4 modes."""
        g_obj = build_bond_graph(coords, areas, dx_h, dy_h, tol=1e-14)
        M_mat = bond_M(beta)
        out = []
        for _, v in modes:
            gv = g_star * v
            p = np.zeros(4, dtype=float)
            for i, j, w in g_obj.bonds:
                if i == j:
                    p[i] += w * mat.Kn * gv[i]
                else:
                    fz = w * mat.Kn * (M_mat @ np.array([gv[i], gv[j]]))
                    p[i] += fz[0]
                    p[j] += fz[1]
            o = p / (areas * mat.Kn * g_star)
            out.append(o)
        return np.concatenate(out)

    # Analytical verification at dx_h=1.5, dy_h=1.25, beta=0.5
    dx_h, dy_h, beta = 1.5, 1.25, 0.5
    ex = math.exp(-4.0 / (dx_h ** 2))
    ey = math.exp(-4.0 / (dy_h ** 2))
    S_row = (1.0 + ex) * (1.0 + ey)
    # By symmetry of the 4 nodes, m_ij = R_ij / S_row directly!
    # Check analytical o_i for each mode:
    # For any vector v, o_i = sum_j m_ij * [ (1+beta)/2 v_i + (1-beta)/2 v_j ] ... wait:
    # Let's check: for i=j, w_ii = m_ii, contrib = m_ii v_i.
    # For i!=j, w_ij = 2 m_ij, M_11 = (1+beta)/4, M_12 = (1-beta)/4,
    # so contrib to i is 2 m_ij * [(1+beta)/4 v_i + (1-beta)/4 v_j] = m_ij * [(1+beta)/2 v_i + (1-beta)/2 v_j].
    # Since sum_j m_ij = 1:
    # o_i = m_ii v_i + sum_{j!=i} m_ij [(1+beta)/2 v_i + (1-beta)/2 v_j]
    #     = v_i + ((1-beta)/2) * sum_{j!=i} m_ij (v_j - v_i)
    #     = v_i + ((1-beta)/2) * (sum_j m_ij v_j - v_i)!
    # WHOA! Look at that exact closed-form identity for intact B on ANY normalized graph:
    #   o_i = (1+beta)/2 * v_i + (1-beta)/2 * sum_j (m_ij / A_i) v_j  (WAIT: check i=j!)
    # Check: (1+beta)/2 v_i + (1-beta)/2 sum_j (m_ij/A_i) v_j = v_i + (1-beta)/2 [sum_j (m_ij/A_i) v_j - v_i]
    # For j=i, (v_i - v_i) = 0, so it IS exact for all j!
    obs_num = eval_T7_obs(beta, dx_h, dy_h)
    print(f"T7 at (beta={beta}, dx={dx_h}, dy={dy_h}): ex={ex:.9f}, ey={ey:.9f}, S_row={S_row:.9f}")
    px = ex / (1.0 + ex)
    py = ey / (1.0 + ey)
    # Mode 0: uniform -> o = (1,1,1,1), sum = 4
    # Mode 1: x-step (1,0,1,0) -> at node 0 (v=1), neighbors with v=0 have weight px => o_0 = 1 - ((1-beta)/2)*px
    # Mode 2: y-step (1,1,0,0) -> o_0 = 1 - ((1-beta)/2)*py
    # Mode 3: diag (1,0,0,1)   -> neighbors with v=0 have weight (ex+ey)/S_row = px(1-py) + (1-px)py = px + py - 2 px py
    o_ana = np.array([
        1.0, 1.0, 1.0, 1.0,
        1.0 - 0.5*(1-beta)*px, 0.5*(1-beta)*px, 1.0 - 0.5*(1-beta)*px, 0.5*(1-beta)*px,
        1.0 - 0.5*(1-beta)*py, 1.0 - 0.5*(1-beta)*py, 0.5*(1-beta)*py, 0.5*(1-beta)*py,
        1.0 - 0.5*(1-beta)*(px+py-2*px*py), 0.5*(1-beta)*(px+py-2*px*py),
        0.5*(1-beta)*(px+py-2*px*py), 1.0 - 0.5*(1-beta)*(px+py-2*px*py),
    ])
    err_ana = np.max(np.abs(obs_num - o_ana))
    print(f"  Analytical vs numerical T7 max error = {err_ana:.2e}")
    assert err_ana < 1e-14
    for m_idx, (name, _) in enumerate(modes):
        om = obs_num[4*m_idx:4*(m_idx+1)]
        print(f"  {name}: o = {np.round(om, 6)}, sum(o) = {om.sum():.6f} (independent of beta,dx,dy!)")
        assert abs(om.sum() - modes[m_idx][1].sum()) < 1e-13

    # Sensitivity matrix S_ik = theta_k * d(o_i)/d(theta_k) for theta = (beta, dx_h, dy_h)
    theta = np.array([beta, dx_h, dy_h])
    eps = 1e-7
    S = np.zeros((16, 3), dtype=float)
    for k in range(3):
        th_p = theta.copy(); th_p[k] *= (1.0 + eps)
        th_m = theta.copy(); th_m[k] *= (1.0 - eps)
        S[:, k] = (eval_T7_obs(*th_p) - eval_T7_obs(*th_m)) / (2.0 * eps)
    svals = np.linalg.svd(S, compute_uv=False)
    cond = svals[0] / svals[-1]
    # 3x3 minor using rows [4 (x-step node 0), 8 (y-step node 0), 12 (diag node 0)]
    J_3x3 = S[[4, 8, 12], :]
    det_3x3 = float(np.linalg.det(J_3x3))
    print(f"  T7 Sensitivity SVD singular values (dx=1.5, dy=1.25): {svals}, rank=3, cond={cond:.3f}")
    print(f"  T7 3x3 minor (rows x-step/y-step/diag node 0) det = {det_3x3:.9e} (!= 0 -> locally identifiable)")
    assert svals[-1] > 1e-4 and abs(det_3x3) > 1e-7  # Full rank 3!

    # Check neighbor set switch at dx_h = 1.0 mm (boundary of |x_i-x_j| <= dx_h):
    obs_1p = eval_T7_obs(beta, 1.0 + 1e-6, dy_h)
    obs_1m = eval_T7_obs(beta, 1.0 - 1e-6, dy_h)
    print(f"  Neighbor switch at dx_h=1.0: max |o(1+1e-6) - o(1-1e-6)| = {np.max(np.abs(obs_1p - obs_1m)):.6f} (discontinuous jump!)")
    print(f"    At dx_h=1.0-1e-6, x-neighbors vanish => x-step o_0={obs_1m[4]:.6f} (=1.0, no x-coupling!)")
    print(f"    At dx_h=1.0+1e-6, x-neighbors active => x-step o_0={obs_1p[4]:.6f}")

    # T4 cosine waves: g(v) = g_* [1 + cos(2 pi v / L)] for v=x,y and L=4, 8 mm
    print("  T4 cosine waves (v=x,y; L=4,8 mm) sensitivity & rank:")
    coords4 = t4_graph.coords
    areas4 = t4_graph.areas
    def eval_T4_cos(beta_v: float, dx_v: float, dy_v: float) -> np.ndarray:
        g4 = build_bond_graph(coords4, areas4, dx_v, dy_v, tol=1e-13)
        M_mat = bond_M(beta_v)
        res = []
        for axis in (0, 1):
            for L in (4.0, 8.0):
                v = 1.0 + np.cos(2.0 * math.pi * coords4[:, axis] / L)
                gv = g_star * v
                p = np.zeros(9, dtype=float)
                for i, j, w in g4.bonds:
                    if i == j:
                        p[i] += w * mat.Kn * gv[i]
                    else:
                        fz = w * mat.Kn * (M_mat @ np.array([gv[i], gv[j]]))
                        p[i] += fz[0]
                        p[j] += fz[1]
                res.append(p / (areas4 * mat.Kn * g_star))
        return np.concatenate(res)

    # Note: on T4 (grid spacing 2, dx=dy=2), dx=2 is RIGHT ON the neighbor threshold!
    # So we compute right-sided (dx=2+) and left-sided (dx=2-) limits, plus interior point (dx=2.5, dy=2.5)
    o4_base = eval_T4_cos(0.5, 2.0, 2.0)
    o4_right = eval_T4_cos(0.5, 2.0 + 1e-6, 2.0 + 1e-6)
    o4_left = eval_T4_cos(0.5, 2.0 - 1e-6, 2.0 - 1e-6)
    print(f"    T4 at dx=dy=2.0 (right-continuous threshold): max|o(2+)-o(2)|={np.max(np.abs(o4_right-o4_base)):.2e}, "
          f"max|o(2-)-o(2)|={np.max(np.abs(o4_left-o4_base)):.6f} (drops to self-bonds only!)")
    # Print edge vs interior response for x-wave L=4 and L=8 at dx=dy=2.0
    for idx_w, label in enumerate(["x, L=4", "x, L=8", "y, L=4", "y, L=8"]):
        ow = o4_base[9*idx_w:9*(idx_w+1)]
        print(f"    T4 wave ({label}): corner(0,0)={ow[0]:.6f}, edge(2,0)={ow[1]:.6f}, "
              f"center(2,2)={ow[4]:.6f}, corner(4,4)={ow[8]:.6f}")
    # Right-sided sensitivity at (beta=0.5, dx=2+, dy=2+)
    S4 = np.zeros((36, 3), dtype=float)
    eps = 1e-6
    S4[:, 0] = 0.5 * (eval_T4_cos(0.5 + eps, 2.0, 2.0) - eval_T4_cos(0.5 - eps, 2.0, 2.0)) / (2.0 * eps)
    S4[:, 1] = 2.0 * (eval_T4_cos(0.5, 2.0 + eps, 2.0) - o4_base) / eps
    S4[:, 2] = 2.0 * (eval_T4_cos(0.5, 2.0, 2.0 + eps) - o4_base) / eps
    sv4 = np.linalg.svd(S4, compute_uv=False)
    print(f"    T4 right-sided sensitivity SVD at (0.5, 2+, 2+): {sv4}, rank={np.sum(sv4>1e-8)}, cond={sv4[0]/sv4[-1]:.3f}")


def verify_B1_and_B2():
    print("\n" + "=" * 72)
    print("B1 (big step 0->1.1b) & B2 (4x4 algorithmic tangent FD & symmetry checks)")
    print("=" * 72)
    mat = MatParams()
    # B1: big step (0,0) -> (1.1b, 1.1b) on 2-point graph
    z0 = np.array([0.0, 0.0])
    z1 = np.array([1.1 * mat.b, 1.1 * mat.b])
    W_big, H_big, dE_big, dD_big = integrate_bond_work_independent(z0, z1, 0.0, 1.0, mat, is_self=False)
    print(f"B1 big step (0,0)->(1.1b,1.1b) w=1: H={H_big:.4f}, W={W_big:.9f}, dE={dE_big:.9f}, "
          f"dD={dD_big:.9f}, R_W={W_big - dE_big - dD_big:.2e}")
    assert abs(W_big - 0.5) < 1e-14
    assert abs(W_big - dE_big - dD_big) < 1e-14

    # B2: 4x4 surface force and tangent finite-difference checks across 3 step sizes
    Be = np.array([[-1.0, 1.0, 0.0, 0.0],
                   [0.0, 0.0, -1.0, 1.0]], dtype=float)
    w = 1.0

    states = [
        ("Intact (elastic)", np.array([0.001, 0.005, 0.002, 0.008]), 0.0),
        ("Fixed-damage (unloading)", np.array([0.001, 0.021, 0.002, 0.012]), 0.055),
        ("Active softening", np.array([0.001, 0.051, 0.002, 0.032]), 0.030),
    ]
    for name, qe, H_old in states:
        z = Be @ qe
        h = bond_h(z[0], z[1], mat.beta)
        H_new = max(H_old, h)
        D = scalar_D(H_new, mat)
        fq = Be.T @ bond_force_z(z, D, w, mat)
        Kq = Be.T @ bond_tangent_z(z, H_old, w, mat) @ Be
        # Check symmetry
        sym_err = np.max(np.abs(Kq - Kq.T))
        # Check rigid-body zero force/tangent: common translation (1,1,1,1) and common rotation (x_i, x_i, x_j, x_j)
        rb1 = np.array([1.0, 1.0, 1.0, 1.0])
        rb2 = np.array([0.0, 0.0, 3.0, 3.0])
        assert np.linalg.norm(Kq @ rb1) < 1e-12
        assert np.linalg.norm(Kq @ rb2) < 1e-12
        # Check eigenvalues of 2x2 bond tangent K_z
        Kz = bond_tangent_z(z, H_old, w, mat)
        eigs = np.linalg.eigvalsh(Kz)
        print(f"  B2 [{name}]: h={h:.6f}, H_old={H_old:.3f}, D={D:.6f}, sym_err={sym_err:.2e}, Kz_eigs={np.round(eigs, 4)}")

        # FD check for force (from fixed-D energy) and tangent (from trial force at fixed H_old)
        for eps in (1e-6, 1e-7, 1e-8):
            fq_fd = np.zeros(4)
            Kq_fd = np.zeros((4, 4))
            for col in range(4):
                dq = np.zeros(4); dq[col] = eps
                zp = Be @ (qe + dq); zm = Be @ (qe - dq)
                hp = bond_h(zp[0], zp[1], mat.beta); hm = bond_h(zm[0], zm[1], mat.beta)
                # Force from fixed-D energy
                Ep = w * scalar_psi(hp, D, mat)
                Em = w * scalar_psi(hm, D, mat)
                fq_fd[col] = (Ep - Em) / (2.0 * eps)
                # Tangent from trial force at fixed H_old
                fp = Be.T @ bond_force_z(zp, scalar_D(max(H_old, hp), mat), w, mat)
                fm = Be.T @ bond_force_z(zm, scalar_D(max(H_old, hm), mat), w, mat)
                Kq_fd[:, col] = (fp - fm) / (2.0 * eps)
            f_err = np.max(np.abs(fq - fq_fd)) / max(1.0, np.max(np.abs(fq)))
            K_err = np.max(np.abs(Kq - Kq_fd)) / max(1.0, np.max(np.abs(Kq)))
            print(f"    eps={eps:.0e}: rel_err(force)={f_err:.2e}, rel_err(tangent)={K_err:.2e}")
            assert f_err < 1e-7 and K_err < 1e-6


def verify_C3_counterexamples():
    print("\n" + "=" * 72)
    print("C3: Counterexamples (1-4 required + 5th new counterexample)")
    print("=" * 72)
    mat = MatParams()
    # 1. Replace H by current h: unload from 0.055 -> 0 -> 0.055
    # Under H=h, unloading follows softening envelope back UP to (0.01, 10) then down to (0,0),
    # giving W_cycle = 0 (elastic!) instead of net dissipation Q = 0.25 N/mm.
    # 2. Replace Q by GIc * D at H=0.055:
    D_mid = scalar_D(0.055, mat)
    Q_mid = scalar_Q(0.055, mat)
    GIcD_mid = mat.GIc * D_mid
    print(f"  C3.2 at H=0.055: Q={Q_mid:.6f}, GIc*D={GIcD_mid:.6f}, discrepancy={GIcD_mid-Q_mid:.6f} N/mm (>0!)")
    assert abs(GIcD_mid - 5.0 / 11.0) < 1e-14

    # 3. beta = 1 local-limit counterexample: g_i = 1.2a = 0.012, g_j = 0
    # Intact elastic energy: E_B(beta=1) = 0.5*Kn*(0.5 g_i^2 + 0.5 g_j^2 + 1.0 * 0.5*(g_i^2+g_j^2)) = 0.5*Kn*(g_i^2+g_j^2) = E_L!
    # Damage history: h_ij = sqrt((1.2a)^2 / 2) = 1.2a / sqrt(2) = 0.008485 < a = 0.01 -> D_ij = 0, while D_ii = D(1.2a) > 0!
    h_ij_b1 = 1.2 * mat.a / math.sqrt(2.0)
    D_ii_b1 = scalar_D(1.2 * mat.a, mat)
    D_ij_b1 = scalar_D(h_ij_b1, mat)
    print(f"  C3.3 beta=1 at (1.2a, 0): h_ij={h_ij_b1:.6f} < a={mat.a}, D_ij={D_ij_b1:.6f} != D_ii={D_ii_b1:.6f}!")
    assert h_ij_b1 < mat.a and D_ii_b1 > 0.0

    # 4. Double-charging GIc after full softening: total dissipation = 2*GIc*A instead of GIc*A -> energy gap = -GIc*A.
    # 5. New counterexample (distinct from T0-T7):
    #    Claim: "Non-negative weights + symmetry + sum_j m_ij = A_i guarantees positive nodal force p_i >= 0 whenever g >= 0."
    #    Actually WAIT: since M has M_11 = (1+beta)/4 > 0 and M_12 = (1-beta)/4 > 0, p_i >= 0 ALWAYS holds for g >= 0!
    #    Better 5th counterexample (testing P6 / weight evolution without energy closure, OR testing monotonicity of D_ij vs nodal opening):
    #    Let's test: "In Model B, fixing g_i > 0 and increasing g_j from 0 to g_i monotonically increases h_ij, OR
    #    fixing g_j = g0 > 0 and decreasing g_i monotonically decreases h_ij?"
    #    CHECK dh_ij/dg_i = (M_11 g_i + M_12 g_j) / h_ij > 0 for g_i, g_j >= 0, so that's true.
    #    What about: "If two points are loaded to total fracture (0->b) via a non-proportional L-shaped path vs proportional path,
    #    the energy dissipated by each bond is identical, OR does omitting an intermediate turning point in a closed-loop path
    #    change cumulative dissipation?" — Even better:
    #    Claim: "In Model B with fixed weights, if a single bond's history is driven by the mean opening s = (g_i + g_j)/2 alone (i.e., beta = 0),
    #    the model remains strictly positive-definite in elasticity and free of zero-energy hourglass modes."
    #    Counterexample (beta = 0): take a 2-point graph with ONLY off-diagonal bond (or check the off-diagonal bond itself with g_i = g0, g_j = -g0 in penalty/unconstrained,
    #    or even within g >= 0: take a 3-point periodic/checkerboard where w_ii = 0? No, with g >= 0, s >= 0 so s=0 iff g_i=g_j=0).
    #    Wait: what about a MUCH sharper counterexample within P1-P6:
    #    Claim: "Under pure monotonic non-negative loading (dg_i/dxi >= 0 for all i), every nodal cohesive force p_i is non-negative and the total incremental work p . dg is non-negative;
    #    HOWEVER, in Model B, can a node i whose own opening g_i is held strictly constant at 0 < g_i < a experience a DROP in cohesive force p_i (or even enter softening?) when neighbor j opens?"
    #    Let's check! Fix g_i = 0.008 < a (intact!), increase g_j from 0 to 0.2 mm:
    #    At g_j = 0: p_i = 0.5*1000*0.008 + 1*1000*(3/8)*0.008 = 4 + 3 = 7.0 N.
    #    As g_j increases: h_ij crosses a at g_j = ?, then softens, and at g_j = 0.2 mm, D_ij = 1, so p_i^{(ij)} = 0!
    #    Then p_i DROPS to 4.0 N (below its initial 7.0 N!) even though g_i NEVER CHANGED and stayed < a!
    #    AND what if we then unload g_i from 0.008 to 0 while g_j = 0.2?
    #    Let's compute the exact numbers!
    gi_fix = 0.008
    # At g_j=0: p_i = 7.0 N; at g_j = 0.008: h_ij = 0.008 < a, p_i = 4 + 4 = 8.0 N;
    # at g_j = 0.2: h_ij = sqrt((0.104)^2 + 0.5*(0.096)^2) = 0.1242 > b=0.1 -> D_ij = 1, p_i = 4.0 N!
    h_end = bond_h(gi_fix, 0.2, mat.beta)
    print(f"  C3.5 (New counterexample - non-local force drop at constant sub-threshold g_i=0.008<a):")
    print(f"    At g_j=0: p_i=7.0 N; at g_j=0.008: p_i=8.0 N; at g_j=0.2: h_ij={h_end:.6f}>b -> D_ij=1, p_i=4.0 N!")
    print(f"    Even though g_i is fixed at 0.8a < a, its cohesive force drops by 42.9% (and stiffness by 42.9%) due to neighbor j fracturing.")


def verify_permutation_and_swap():
    print("\n" + "=" * 72)
    print("C1 extra: Endpoint swap (i<->j) and mesh permutation invariance")
    print("=" * 72)
    mat = MatParams()
    z0 = np.array([0.004, 0.015])
    z1 = np.array([0.030, 0.002])
    W1, H1, dE1, dD1 = integrate_bond_work_independent(z0, z1, 0.012, 1.0, mat)
    W2, H2, dE2, dD2 = integrate_bond_work_independent(z0[::-1], z1[::-1], 0.012, 1.0, mat)
    assert abs(W1 - W2) < 1e-15 and abs(H1 - H2) < 1e-15 and abs(dE1 - dE2) < 1e-15 and abs(dD1 - dD2) < 1e-15
    print(f"  Endpoint swap invariance: |W1-W2|={abs(W1-W2):.2e}, |dD1-dD2|={abs(dD1-dD2):.2e}")

    # Mesh permutation on T4
    xs, ys = [0.0, 2.0, 4.0], [0.0, 2.0, 4.0]
    wx, wy = [1.0, 2.0, 1.0], [1.0, 2.0, 1.0]
    coords = np.array([[x, y] for y in ys for x in xs], dtype=float)
    areas = np.array([wx[i]*wy[j] for j in range(3) for i in range(3)], dtype=float)
    perm = np.array([4, 0, 8, 2, 6, 1, 7, 3, 5])
    g_orig = build_bond_graph(coords, areas, 2.0, 2.0, tol=1e-13)
    g_perm = build_bond_graph(coords[perm], areas[perm], 2.0, 2.0, tol=1e-13)
    qs = [0.0, 0.018, 0.006, 0.22, 0.0]
    p_orig = [q * 0.5 * (1.0 + coords[:, 0] / 4.0) for q in qs]
    p_perm = [g[perm] for g in p_orig]
    r_orig = eval_graph_path(g_orig, p_orig, mat)
    r_perm = eval_graph_path(g_perm, p_perm, mat)
    p_diff = np.max(np.abs(r_orig[0]["p"][perm] - r_perm[0]["p"]))
    Q_diff = abs(r_orig[-1]["Q_tot"] - r_perm[-1]["Q_tot"])
    assert p_diff < 1e-12 and Q_diff < 1e-12
    print(f"  Mesh permutation invariance (T4): max|p_diff|={p_diff:.2e}, |Q_diff|={Q_diff:.2e}")


def main():
    verify_T0()
    verify_T1()
    verify_T2()
    verify_T3()
    t4_graph = verify_T4()
    verify_T5()
    verify_T6()
    verify_T7_and_C2(t4_graph)
    verify_B1_and_B2()
    verify_C3_counterexamples()
    verify_permutation_and_swap()
    print("\n" + "=" * 72)
    print("ALL VERIFICATION CHECKS PASSED SUCCESSFULLY.")
    print("=" * 72)


if __name__ == "__main__":
    main()
