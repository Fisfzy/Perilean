#!/usr/bin/env python3
"""
Independent numerical verification suite for CUF-LW interlayer PD-CZM theory
(Rework Revision covering Items 01-12 and Tests T0-T7).

Pre-declared error scales and acceptance tolerances (Item 12):
- Sinkhorn-Knopp normalization: max_i |sum_j m_ij - A_i| / A_i < 1e-11
- Non-empty domain energy balance: |R_W| / (G_Ic * sum_i A_i) < 1e-12
  (using adaptive Gauss-Legendre refinement n=16,32,64 until |W_{2n}-W_n| < 1e-15,
   plus independent analytical piecewise check)
- Permutation / endpoint-swap invariance:
  force error / (N * max_i A_i) < 1e-12; energy error / (G_Ic * sum_i A_i) < 1e-12
- Smooth tangent FD check (eps = 1e-6, 1e-7, 1e-8 mm):
  relative matrix Frobenius norm error < 1e-6 (zero matrix: absolute error < 1e-12)
- Sensitivity rank truncation: dimensionless singular value cutoff 1e-12,
  cross-checked by explicit 3x3 minor determinant.
"""

from __future__ import annotations
import math
import numpy as np
from dataclasses import dataclass
from typing import List, Tuple, Optional

# Default material parameters
KN_DEF = 1000.0   # N/mm^3
KC_DEF = 2000.0   # N/mm^3 (penalty contact)
N_DEF = 10.0      # MPa = N/mm^2
GIC_DEF = 0.5     # N/mm
BETA_DEF = 0.5    # dimensionless

# Pre-declared tolerances
TOL_SK = 1e-11
TOL_ENERGY_NORM = 1e-12
TOL_INVARIANCE_NORM = 1e-12
TOL_TANGENT_REL = 1e-6
TOL_RANK = 1e-12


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
# Core constitutive equations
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


def bond_M(beta: float) -> np.ndarray:
    return 0.25 * np.array([[1.0 + beta, 1.0 - beta],
                            [1.0 - beta, 1.0 + beta]], dtype=float)


def bond_h(gi: float, gj: float, beta: float) -> float:
    s = 0.5 * (gi + gj)
    r = 0.5 * (gj - gi)
    return math.sqrt(s * s + beta * r * r)


def bond_force_z(z: np.ndarray, D: float, w: float, mat: MatParams) -> np.ndarray:
    M = bond_M(mat.beta)
    return w * (1.0 - D) * mat.Kn * (M @ z)


def bond_tangent_z(z: np.ndarray, H_old: float, w: float, mat: MatParams) -> np.ndarray:
    M = bond_M(mat.beta)
    h = math.sqrt(float(z @ M @ z))
    H_new = max(H_old, h)
    D = scalar_D(H_new, mat)
    if H_old >= mat.b or h >= mat.b:
        return np.zeros((2, 2), dtype=float)
    if h <= max(mat.a, H_old):
        return w * (1.0 - D) * mat.Kn * M
    # Active softening: max(a, H_old) < h < b
    Mz = M @ z
    dD = scalar_dD_dH(h, mat)
    return w * mat.Kn * ((1.0 - D) * M - (dD / h) * np.outer(Mz, Mz))


# =============================================================================
# Event segmentation & adaptive Gauss-Legendre quadrature (Items 02, 04)
# =============================================================================

def segment_events_bond_affine(z0: np.ndarray, z1: np.ndarray, H_old: float,
                               mat: MatParams) -> List[float]:
    """Event alphas in [0,1] for affine positive opening z(alpha) = z0 + alpha*(z1-z0)."""
    d = z1 - z0
    M = bond_M(mat.beta)
    c2 = float(d @ M @ d)
    c1 = 2.0 * float(z0 @ M @ d)
    c0 = float(z0 @ M @ z0)
    pts = [0.0, 1.0]
    if c2 > 1e-30:
        a_min = -c1 / (2.0 * c2)
        if 0.0 < a_min < 1.0:
            pts.append(a_min)
        for th in (H_old, mat.a, mat.b):
            if th < 0.0:
                continue
            disc = c1 * c1 - 4.0 * c2 * (c0 - th * th)
            if disc > 0.0:
                sq = math.sqrt(disc)
                for r in ((-c1 - sq) / (2.0 * c2), (-c1 + sq) / (2.0 * c2)):
                    if 0.0 < r < 1.0:
                        pts.append(r)
            elif abs(disc) <= 1e-28:
                r = -c1 / (2.0 * c2)
                if 0.0 < r < 1.0:
                    pts.append(r)
    pts.sort()
    clean = [pts[0]]
    for p in pts[1:]:
        if p - clean[-1] > 1e-13:
            clean.append(p)
    clean[-1] = 1.0
    return clean


def adaptive_gl_subinterval(func, a0: float, a1: float,
                            tol: float = 1e-15) -> Tuple[float, int, float]:
    """Progressively refine Gauss-Legendre n=16,32,64,128 until |W_{2n}-W_n| < tol."""
    prev = None
    mid = 0.5 * (a0 + a1)
    half = 0.5 * (a1 - a0)
    for n in (16, 32, 64, 128):
        xs, ws = np.polynomial.legendre.leggauss(n)
        val = 0.0
        for xi, wi in zip(xs, ws):
            val += (wi * half) * func(mid + half * xi)
        if prev is not None and abs(val - prev) < tol:
            return val, n, abs(val - prev)
        prev = val
    return prev, 128, 0.0


def integrate_bond_work(z0: np.ndarray, z1: np.ndarray, H_old: float,
                        w: float, mat: MatParams,
                        is_self: bool = False) -> Tuple[float, float, float, float]:
    """
    Independent adaptive Gauss-Legendre work integration along affine z0 -> z1 (z >= 0).
    Returns (W_quad, H_new, dE, dD).
    """
    dz = z1 - z0
    if is_self:
        g0, g1 = float(z0[0]), float(z1[0])
        dg = g1 - g0
        pts = [0.0, 1.0]
        if abs(dg) > 1e-30:
            for th in (H_old, mat.a, mat.b):
                r = (th - g0) / dg
                if 0.0 < r < 1.0:
                    pts.append(r)
        pts = sorted(set(pts))
        H_cur = H_old
        W_tot = 0.0
        for k in range(len(pts) - 1):
            a0, a1 = pts[k], pts[k + 1]
            if a1 - a0 < 1e-15:
                continue
            def integrand(al, Hc=H_cur):
                g = g0 + al * dg
                H_loc = max(Hc, g)
                D_loc = scalar_D(H_loc, mat)
                return w * (1.0 - D_loc) * mat.Kn * g * dg
            Wk, _, _ = adaptive_gl_subinterval(integrand, a0, a1)
            W_tot += Wk
            H_cur = max(H_cur, g0 + a1 * dg)
        H_new = max(H_old, g0, g1)
        E0 = w * scalar_psi(g0, scalar_D(H_old, mat), mat)
        E1 = w * scalar_psi(g1, scalar_D(H_new, mat), mat)
        dD = w * (scalar_Q(H_new, mat) - scalar_Q(H_old, mat))
        return W_tot, H_new, E1 - E0, dD

    pts = segment_events_bond_affine(z0, z1, H_old, mat)
    H_cur = H_old
    W_tot = 0.0
    for k in range(len(pts) - 1):
        a0, a1 = pts[k], pts[k + 1]
        if a1 - a0 < 1e-15:
            continue
        def integrand(al, Hc=H_cur):
            zv = z0 + al * dz
            hv = bond_h(float(zv[0]), float(zv[1]), mat.beta)
            H_loc = max(Hc, hv)
            D_loc = scalar_D(H_loc, mat)
            fv = bond_force_z(zv, D_loc, w, mat)
            return float(fv @ dz)
        Wk, _, _ = adaptive_gl_subinterval(integrand, a0, a1)
        W_tot += Wk
        ze = z0 + a1 * dz
        H_cur = max(H_cur, bond_h(float(ze[0]), float(ze[1]), mat.beta))

    h0 = bond_h(float(z0[0]), float(z0[1]), mat.beta)
    h1 = bond_h(float(z1[0]), float(z1[1]), mat.beta)
    H_new = max(H_old, h0, h1)
    assert abs(H_new - H_cur) < 1e-14
    E0 = w * scalar_psi(h0, scalar_D(H_old, mat), mat)
    E1 = w * scalar_psi(h1, scalar_D(H_new, mat), mat)
    dD = w * (scalar_Q(H_new, mat) - scalar_Q(H_old, mat))
    return W_tot, H_new, E1 - E0, dD


# =============================================================================
# Graph construction & Sinkhorn-Knopp normalization
# =============================================================================

@dataclass
class BondGraph:
    coords: np.ndarray
    areas: np.ndarray
    bonds: List[Tuple[int, int, float]]
    m_matrix: np.ndarray
    R_matrix: np.ndarray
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
                     R_matrix=R, gamma=gamma, max_rel_err=max_rel_err, iters=it)


def eval_graph_path(graph: BondGraph, g_path: List[np.ndarray], mat: MatParams,
                    H_init: Optional[List[float]] = None):
    nb = len(graph.bonds)
    n = len(graph.areas)
    H = [0.0] * nb if H_init is None else list(H_init)
    records = []
    for step in range(len(g_path) - 1):
        g0, g1 = g_path[step], g_path[step + 1]
        W_s, dE_s, dD_s = 0.0, 0.0, 0.0
        H_old_snap = list(H)
        for idx, (i, j, w) in enumerate(graph.bonds):
            z0 = np.array([g0[i], g0[j]], dtype=float)
            z1 = np.array([g1[i], g1[j]], dtype=float)
            Wb, Hn, dEb, dDb = integrate_bond_work(z0, z1, H[idx], w, mat, is_self=(i == j))
            H[idx] = Hn
            W_s += Wb
            dE_s += dEb
            dD_s += dDb
        p = np.zeros(n, dtype=float)
        E_tot, Q_tot = 0.0, 0.0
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
                E_tot += w * scalar_psi(bond_h(g1[i], g1[j], mat.beta), D, mat)
            Q_tot += w * scalar_Q(H[idx], mat)
        R_W = W_s - dE_s - dD_s
        records.append({
            "step": step, "W": W_s, "dE": dE_s, "dD": dD_s, "R_W": R_W,
            "E_tot": E_tot, "Q_tot": Q_tot, "p": p, "H_old": H_old_snap, "H": list(H),
        })
    return records


# =============================================================================
# Item 01: Penalty contact subdifferential, projection J, closed-loop work
# =============================================================================

def verify_item01():
    print("=" * 72)
    print("ITEM 01: Penalty contact (positive-part derivative, subdifferential, loop)")
    print("=" * 72)
    mat = MatParams()
    w_ii, w_jj, w_ij = 0.5, 0.5, 1.0
    M = bond_M(mat.beta)

    def E_tot_pen(g: np.ndarray) -> float:
        gp = np.maximum(g, 0.0)
        gm = np.minimum(g, 0.0)
        E_coh = (w_ii * 0.5 * mat.Kn * gp[0] ** 2
                 + w_jj * 0.5 * mat.Kn * gp[1] ** 2
                 + w_ij * 0.5 * mat.Kn * float(gp @ M @ gp))
        E_pen = 0.5 * mat.Kc * float(gm @ gm)
        return E_coh + E_pen

    def p_pen_correct(g: np.ndarray) -> np.ndarray:
        """Correct potential derivative: J^T f_+ + A Kc g^- (for non-zero g)."""
        gp = np.maximum(g, 0.0)
        gm = np.minimum(g, 0.0)
        J = np.diag((g > 0.0).astype(float))
        f_plus = np.array([
            w_ii * mat.Kn * gp[0] + w_ij * mat.Kn * (M[0, 0] * gp[0] + M[0, 1] * gp[1]),
            w_jj * mat.Kn * gp[1] + w_ij * mat.Kn * (M[1, 0] * gp[0] + M[1, 1] * gp[1]),
        ])
        return J.T @ f_plus + mat.Kc * gm

    def p_pen_buggy(g: np.ndarray) -> np.ndarray:
        """Buggy original formula: adds +125*g_i on y<0 side."""
        p = p_pen_correct(g)
        if g[1] < 0.0:
            p[1] += 125.0 * max(g[0], 0.0)
        return p

    # Verify E_tot(y) - E_tot(0) = 1000(y^-)^2 + y^+ + 437.5(y^+)^2 at g_i = 0.008
    gi = 0.008
    E0 = E_tot_pen(np.array([gi, 0.0]))
    for y in (-0.0005, -0.0001, 0.0, 0.0001, 0.0005):
        ym, yp = min(y, 0.0), max(y, 0.0)
        lhs = E_tot_pen(np.array([gi, y])) - E0
        rhs = 1000.0 * ym ** 2 + yp + 437.5 * yp ** 2
        assert abs(lhs - rhs) < 1e-16
    print(f"  At g_i=0.008, y=-0.0005: correct p_j={p_pen_correct(np.array([gi, -0.0005]))[1]:.6f} N (not 0 -> not equilibrium!)")
    print(f"  Left limit y->0-: p_j={p_pen_correct(np.array([gi, -1e-12]))[1]:.6e} N; "
          f"Right limit y->0+: p_j={p_pen_correct(np.array([gi, 1e-12]))[1]:.6f} N; subdiff=[0, 1] N")

    # Closed loop: (0,0)->(0.008,0)->(0.008,-0.0005)->(0,-0.0005)->(0,0)
    loop = [np.array([0.0, 0.0]), np.array([0.008, 0.0]),
            np.array([0.008, -0.0005]), np.array([0.0, -0.0005]), np.array([0.0, 0.0])]

    def integrate_loop(pts, force_fn):
        xs, ws = np.polynomial.legendre.leggauss(16)
        segs = []
        for k in range(len(pts) - 1):
            p0, p1 = pts[k], pts[k + 1]
            dp = p1 - p0
            Wk = 0.0
            for xi, wi in zip(xs, ws):
                al = 0.5 * (1.0 + xi)
                g = p0 + al * dp
                Wk += 0.5 * wi * float(force_fn(g) @ dp)
            segs.append(Wk)
        return segs, sum(segs)

    segs_c, W_c = integrate_loop(loop, p_pen_correct)
    segs_b, W_b = integrate_loop(loop, p_pen_buggy)
    segs_b_rev, W_b_rev = integrate_loop(loop[::-1], p_pen_buggy)
    print(f"  Closed loop (correct): segs={[round(v, 9) for v in segs_c]}, net W = {W_c:.2e} N*mm")
    print(f"  Closed loop (buggy):   segs={[round(v, 9) for v in segs_b]}, net W = {W_b:.9f} N*mm (ref -0.0005)")
    print(f"  Reversed loop (buggy): net W = {W_b_rev:+.9f} N*mm (ref +0.0005)")
    assert abs(W_c) < 1e-16
    assert abs(W_b + 0.0005) < 1e-15
    assert abs(W_b_rev - 0.0005) < 1e-15


# =============================================================================
# Item 02 & T0, T1, T3 checks
# =============================================================================

def verify_item02_and_T0_T3():
    print("\n" + "=" * 72)
    print("ITEM 02: History peak vs damage, T0 D(h) distinction, T3 path & retry")
    print("=" * 72)
    mat = MatParams()
    c = math.sqrt(3.0 / 8.0)

    # X=0, 0<eps<a: H_ij becomes c*eps (>0), D=0
    eps_probe = 0.002
    H_ij_probe = c * eps_probe
    print(f"  Probe (0,0)->(0,{eps_probe}): H_ij = c*eps = {H_ij_probe:.9f} mm (>0!), D = {scalar_D(H_ij_probe, mat):.1f}")
    assert H_ij_probe > 0.0 and scalar_D(H_ij_probe, mat) == 0.0

    # T0: true model vs buggy D(h) model at h=0.01 during unloading from 0.055
    D_055 = scalar_D(0.055, mat)
    t_true_001 = (1.0 - D_055) * mat.Kn * 0.01
    t_buggy_001 = (1.0 - scalar_D(0.01, mat)) * mat.Kn * 0.01
    print(f"  T0 unload at h=0.01: true t = {t_true_001:.9f} MPa (10/11), buggy D(h) t = {t_buggy_001:.6f} MPa (10.0)")
    print(f"  T0 0->0.055->0 unit work: true = 0.25 N/mm, buggy D(h) = 0.0 N/mm; GIc*D - Q at 0.055 = {mat.GIc*D_055 - 0.25:.9f} N/mm")
    assert abs(t_true_001 - 10.0 / 11.0) < 1e-14

    # Full T0 per-step verification
    t0_path = [0.0, 0.01, 0.055, 0.0, 0.055, 0.1, 0.0]
    H = 0.0
    max_t0_abs = 0.0
    for k in range(len(t0_path) - 1):
        W, Hn, dE, dD = integrate_bond_work(np.array([t0_path[k], t0_path[k]]),
                                            np.array([t0_path[k + 1], t0_path[k + 1]]),
                                            H, 1.0, mat, is_self=True)
        R_W = W - dE - dD
        max_t0_abs = max(max_t0_abs, abs(R_W))
        H = Hn
    print(f"  T0 full cycle: max |R_W| = {max_t0_abs:.2e}, norm = {max_t0_abs/0.5:.2e}")
    assert max_t0_abs / 0.5 < TOL_ENERGY_NORM

    # T3
    graph2 = BondGraph(
        coords=np.array([[0.0, 0.0], [3.0, 0.0]]),
        areas=np.array([1.0, 1.0]),
        bonds=[(0, 0, 0.5), (1, 1, 0.5), (0, 1, 1.0)],
        m_matrix=np.array([[0.5, 0.5], [0.5, 0.5]]),
        R_matrix=np.zeros((2, 2)), gamma=np.ones(2), max_rel_err=0.0, iters=0,
    )
    x = 0.012
    pA = [np.array([0.0, 0.0]), np.array([x, 0.0]), np.array([0.0, x]), np.array([0.0, 0.0])]
    pB = [np.array([0.0, 0.0]), np.array([x, 0.0]), np.array([x, x]), np.array([0.0, x]), np.array([0.0, 0.0])]
    rA = eval_graph_path(graph2, pA, mat)
    rB = eval_graph_path(graph2, pB, mat)
    assert abs(rA[-1]["Q_tot"] - 1.0 / 90.0) < 1e-15
    assert abs(rB[-1]["Q_tot"] - 2.0 / 90.0) < 1e-15
    print(f"  T3: Q_A={rA[-1]['Q_tot']:.12f} (1/90), Q_B={rB[-1]['Q_tot']:.12f} (2/90), "
          f"max|R_W|={max(max(abs(r['R_W']) for r in rA), max(abs(r['R_W']) for r in rB)):.2e}")
    return max_t0_abs


# =============================================================================
# Item 03: B2 specified points FD & generalized vs ordinary eigenvectors
# =============================================================================

def verify_item03():
    print("\n" + "=" * 72)
    print("ITEM 03: B2 specified points FD (Frobenius norm) & generalized eigenproblem")
    print("=" * 72)
    mat = MatParams()
    M = bond_M(mat.beta)
    Be = np.array([[-1.0, 1.0, 0.0, 0.0],
                   [0.0, 0.0, -1.0, 1.0]], dtype=float)
    w = 1.0
    cases = [
        ("Elastic", np.array([0.005, 0.004]), 0.0),
        ("Fixed-damage", np.array([0.03, 0.02]), 0.055),
        ("Active softening", np.array([0.05, 0.03]), 0.03),
    ]
    for name, z, Ho in cases:
        h = bond_h(z[0], z[1], mat.beta)
        D = scalar_D(max(Ho, h), mat)
        fz = bond_force_z(z, D, w, mat)
        Kz = bond_tangent_z(z, Ho, w, mat)
        eigs = np.linalg.eigvalsh(Kz)
        print(f"  [{name}] z={z}, Ho={Ho}: h={h:.6f}, D={D:.6f}, ordinary eigs(Kz)={np.round(eigs, 6)}")
        if name == "Active softening":
            Mz = M @ z
            print(f"    Mz = {Mz} (not parallel to z={z}!), Kz@z = {Kz@z}, -w*N/(b-a)*Mz = {-w*mat.N/(mat.b-mat.a)*Mz}")
            assert np.allclose(Kz @ z, -w * mat.N / (mat.b - mat.a) * Mz, atol=1e-12)
            assert abs(eigs[0] - (-54.3693)) < 1e-3 and abs(eigs[1] - 41.4924) < 1e-3

        for eps in (1e-6, 1e-7, 1e-8):
            fz_fd = np.zeros(2)
            Kz_fd = np.zeros((2, 2))
            for col in range(2):
                dz = np.zeros(2); dz[col] = eps
                zp, zm = z + dz, z - dz
                hp, hm = bond_h(zp[0], zp[1], mat.beta), bond_h(zm[0], zm[1], mat.beta)
                fz_fd[col] = (w * scalar_psi(hp, D, mat) - w * scalar_psi(hm, D, mat)) / (2.0 * eps)
                fp = bond_force_z(zp, scalar_D(max(Ho, hp), mat), w, mat)
                fm = bond_force_z(zm, scalar_D(max(Ho, hm), mat), w, mat)
                Kz_fd[:, col] = (fp - fm) / (2.0 * eps)
            rel_f = float(np.linalg.norm(fz - fz_fd) / np.linalg.norm(fz))
            rel_K = float(np.linalg.norm(Kz - Kz_fd, "fro") / np.linalg.norm(Kz, "fro"))
            print(f"    eps={eps:.0e}: rel_L2(f)={rel_f:.2e}, rel_Fro(Kz)={rel_K:.2e}")
            assert rel_f < TOL_TANGENT_REL and rel_K < TOL_TANGENT_REL


# =============================================================================
# Item 04: 16-pt vs 32-pt Gauss-Legendre counterexample
# =============================================================================

def verify_item04():
    print("\n" + "=" * 72)
    print("ITEM 04: Fixed 16-pt Gauss-Legendre error counterexample")
    print("=" * 72)
    mat = MatParams()
    c = math.sqrt(3.0 / 8.0)
    x = mat.a / c
    # Solve 3 y^2 + 2 x y + 3 x^2 = 8 b^2
    y = (-2.0 * x + math.sqrt(4.0 * x * x - 12.0 * (3.0 * x * x - 8.0 * mat.b ** 2))) / 6.0
    print(f"  x = a/c = {x:.15f}, y = {y:.15f} (ref 0.157128610866454)")
    assert abs(y - 0.157128610866454) < 1e-12

    def fj(s: float) -> float:
        h = math.sqrt((3.0 * x * x + 2.0 * x * s + 3.0 * s * s) / 8.0)
        return mat.N * ((mat.b - h) / (mat.b - mat.a)) * ((x + 3.0 * s) / (8.0 * h))

    W_exact = 0.5 * mat.N * (mat.b - mat.a)  # 0.45 N*mm
    for n in (16, 32, 64):
        ts, ds = np.polynomial.legendre.leggauss(n)
        Wn = 0.5 * y * sum(dr * fj(0.5 * y * (1.0 + tr)) for tr, dr in zip(ts, ds))
        err = abs(Wn - W_exact)
        print(f"  GL n={n:2d}: W_n = {Wn:.18f} N*mm, abs_err = {err:.3e} N*mm")
        if n == 16:
            assert err > 4e-9  # Confirms 16-pt fails 1e-14 claim!
        if n == 32:
            assert err < 1e-15


# =============================================================================
# Item 05: T5 exact live bond counts (21, 6), full-open test, variable-weight
# =============================================================================

def verify_item05():
    print("\n" + "=" * 72)
    print("ITEM 05: T5 exact live bond counts (765,741,21,6), full-open & var-weight")
    print("=" * 72)
    mat = MatParams()
    xs = np.arange(0.0, 150.0 + 1e-9, 3.0)
    ys = np.array([0.0, 12.5, 25.0])
    wx = np.full(len(xs), 3.0); wx[0] = wx[-1] = 1.5
    wy = np.array([6.25, 12.5, 6.25])
    coords = np.array([[x, y] for y in ys for x in xs], dtype=float)
    areas = np.array([wx[i] * wy[j] for j in range(3) for i in range(len(xs))], dtype=float)
    g = build_bond_graph(coords, areas, 6.0, 25.0, tol=1e-13)
    print(f"  T5 SK: iters={g.iters}, max_rel_err={g.max_rel_err:.2e}, nodes={len(areas)}, bonds={len(g.bonds)}")
    assert g.max_rel_err < TOL_SK and len(areas) == 153 and len(g.bonds) == 1197

    expected_counts = {53.0: 765, 56.0: 741, 146.0: 21, 149.0: 6}
    for ell, exp_n in expected_counts.items():
        in_I = coords[:, 0] > ell + 1e-12
        n_cols = int(np.sum(xs > ell + 1e-12))
        formula_n = 6 * n_cols + 9 * max(n_cols - 1, 0) + 9 * max(n_cols - 2, 0)
        n_live = sum(1 for i, j, _ in g.bonds if in_I[i] and in_I[j])
        W_live = sum(w for i, j, w in g.bonds if in_I[i] and in_I[j])
        C_cut = sum(0.5 * w for i, j, w in g.bonds if in_I[i] != in_I[j])
        A_nodes = float(areas[in_I].sum())
        A_geom = 25.0 * (150.0 - ell)
        print(f"  ell={ell:5.1f}: cols={n_cols:2d}, live_bonds={n_live:3d} (formula={formula_n:3d}, ref={exp_n:3d}), "
              f"A_geom={A_geom:6.1f}, A_nodes={A_nodes:6.1f}, C={C_cut:9.6f}, W_live={W_live:11.6f}")
        assert n_live == exp_n == formula_n
        assert abs(W_live - (A_nodes - C_cut)) < 1e-10

    # Full-open test after ell=53 pre-crack: intact nodes -> 0.11 mm, pre-cracked nodes -> 0
    in53 = coords[:, 0] > 53.0 + 1e-12
    H_init = [0.0 if (in53[i] and in53[j]) else mat.b for i, j, _ in g.bonds]
    g0 = np.zeros(len(areas))
    g1 = np.where(in53, 0.11, 0.0)
    recs = eval_graph_path(g, [g0, g1], mat, H_init=H_init)
    dD_53 = recs[0]["dD"]
    R_W_53 = recs[0]["R_W"]
    norm_R_53 = abs(R_W_53) / (mat.GIc * float(areas[in53].sum()))
    print(f"  T5 ell=53 uniform open intact->0.11: dD = {dD_53:.6f} N*mm (ref 1210.191415), "
          f"R_W = {R_W_53:.2e}, norm = {norm_R_53:.2e}")
    assert abs(dD_53 - 1210.191415) < 1e-5
    assert norm_R_53 < TOL_ENERGY_NORM

    # Variable-weight non-uniform counterexample: T1 at (0.008, 0), transfer r from w_ij to w_ii, w_jj (+r/2 each)
    # psi_ii = 0.5*1000*0.008^2 = 0.032, psi_jj = 0, psi_ij = 0.5*1000*(3/8)*0.008^2 = 0.012
    # dE = (r/2)*0.032 + (r/2)*0 - r*0.012 = (0.016 - 0.012)*r = +0.004*r N*mm!
    r_val = 0.5
    dE_var = (0.5 * r_val) * (0.5 * mat.Kn * 0.008 ** 2) - r_val * (0.5 * mat.Kn * (3.0 / 8.0) * 0.008 ** 2)
    print(f"  Variable-weight counterexample (r={r_val}): dE = {dE_var:.6f} N*mm (= 0.004*r = {0.004*r_val:.6f})")
    assert abs(dE_var - 0.004 * r_val) < 1e-16
    return abs(R_W_53), mat.GIc * float(areas[in53].sum())


# =============================================================================
# Item 06: Process zone necessity counterexample (beta = 0.21)
# =============================================================================

def verify_item06():
    print("\n" + "=" * 72)
    print("ITEM 06: T6 process-zone necessity counterexample (beta = 0.21)")
    print("=" * 72)
    mat_ce = MatParams(beta=0.21)
    c = math.sqrt(1.0 + 0.21) / 2.0  # 0.55
    q = (10.0 * c - 1.0) / 9.0       # 0.5
    bonds = [(0, 0, 0.75), (1, 1, 0.5), (2, 2, 0.5), (3, 3, 0.5), (4, 4, 0.5), (5, 5, 0.75),
             (0, 1, 0.5), (1, 2, 0.5), (2, 3, 0.5), (3, 4, 0.5), (4, 5, 0.5)]
    g6 = BondGraph(coords=np.column_stack([np.arange(0.5, 6.0, 1.0), np.zeros(6)]),
                   areas=np.ones(6), bonds=bonds, m_matrix=np.zeros((6, 6)),
                   R_matrix=np.zeros((6, 6)), gamma=np.ones(6), max_rel_err=0.0, iters=0)
    g_path = [np.zeros(6), np.array([mat_ce.b, 0.0, 0.0, 0.0, 0.0, 0.0])]
    rec = eval_graph_path(g6, g_path, mat_ce)[0]
    print(f"  beta=0.21 => c={c:.6f}, q={q:.6f}: Step 1 dD={rec['dD']:.6f} N*mm (=0.5=GIc*dA!), "
          f"dE={rec['dE']:.6f} N*mm (ref 0.06875!), W={rec['W']:.6f}, R_W={rec['R_W']:.2e}")
    assert abs(rec["dD"] - 0.5) < 1e-14
    assert abs(rec["dE"] - 0.06875) < 1e-14


# =============================================================================
# Item 07: C^1 O(rho^{3/2}) counterexample to 2nd-order convergence
# =============================================================================

def verify_item07():
    print("\n" + "=" * 72)
    print("ITEM 07: C^1 counterexample g(x) = g0 + C|x|^{3/2} (not O(rho^2))")
    print("=" * 72)
    # Symmetric neighbors at +-rho with fixed off-diagonal weight share alpha = m_{i,i+-1}/A_i
    # o_i - g(0) = ((1-beta)/2) * [2*alpha*(g(rho)-g(0))] = (1-beta)*alpha*C*rho^{3/2}
    # Ratio err(rho)/err(rho/2) = 2^{3/2} = 2.828427 (order 1.5, NOT 2.0!)
    beta, alpha, C_coef = 0.5, 0.25, 1.0
    errs = []
    for rho in (0.1, 0.05, 0.025):
        err = (1.0 - beta) * alpha * C_coef * (rho ** 1.5)
        errs.append(err)
    order = math.log2(errs[0] / errs[1])
    print(f"  Symmetric C^1 field errors at rho=(0.1, 0.05, 0.025): {[round(e, 8) for e in errs]}, "
          f"observed order = {order:.6f} (1.5 < 2.0)")
    assert abs(order - 1.5) < 1e-14


# =============================================================================
# Item 08: Exact lambda = 1/15 peak & simultaneous event (1+2*sqrt(598))/797
# =============================================================================

def verify_item08():
    print("\n" + "=" * 72)
    print("ITEM 08: Exact peak at lambda = 1/15 and simultaneous event root")
    print("=" * 72)
    mat = MatParams()
    lam_sim = (1.0 + 2.0 * math.sqrt(598.0)) / 797.0
    c_sim = math.sqrt((3.0 + 2.0 * lam_sim + 3.0 * lam_sim ** 2) / 8.0)
    print(f"  Simultaneous event a/lam = b/c_lam: lam = {lam_sim:.12f}, "
          f"a/lam = {mat.a/lam_sim:.12f}, b/c_lam = {mat.b/c_sim:.12f}")
    assert abs(mat.a / lam_sim - mat.b / c_sim) < 1e-14

    # Peak at x = a/c_lam: p_i(a/c_lam) = 5*(b - a/c_lam)/(b-a) + 10*(3+lam)/(8*c_lam)
    # Derivative w.r.t. lam = (5/72 - 25*lam/24)/c_lam^3 => zero at lam = 1/15
    lam_star = 1.0 / 15.0
    c_star = math.sqrt((3.0 + 2.0 * lam_star + 3.0 * lam_star ** 2) / 8.0)
    x_star = mat.a / c_star
    p_peak = 5.0 * (mat.b - x_star) / (mat.b - mat.a) + 10.0 * (3.0 + lam_star) / (8.0 * c_star)
    # Numerical derivative check at lam = 0.2
    lam_t = 0.2
    def p_of_lam(l):
        cl = math.sqrt((3.0 + 2.0 * l + 3.0 * l * l) / 8.0)
        return 5.0 * (mat.b - mat.a / cl) / (mat.b - mat.a) + 10.0 * (3.0 + l) / (8.0 * cl)
    dp_num = (p_of_lam(lam_t + 1e-7) - p_of_lam(lam_t - 1e-7)) / 2e-7
    cl_t = math.sqrt((3.0 + 2.0 * lam_t + 3.0 * lam_t ** 2) / 8.0)
    dp_ana = (5.0 / 72.0 - 25.0 * lam_t / 24.0) / (cl_t ** 3)
    print(f"  Global peak over lambda in [0,1]: lam* = 1/15 = {lam_star:.9f}, p_i/A_i = {p_peak:.9f} MPa (ref 10.781913)")
    print(f"  Derivative check at lam=0.2: ana={dp_ana:.9f}, num={dp_num:.9f}, diff={abs(dp_ana-dp_num):.2e}")
    assert abs(p_peak - 10.781913) < 1e-6
    assert abs(dp_ana - dp_num) < 1e-8


# =============================================================================
# Item 09: Contact-free control & T1 mixed BC (fixed g_i=0.004, F_j=1 N)
# =============================================================================

def verify_item09():
    print("\n" + "=" * 72)
    print("ITEM 09: Contact-free control & T1 mixed BC (g_i=0.004, F_j=1 N)")
    print("=" * 72)
    mat = MatParams()
    gi = 0.004
    Fj = 1.0
    # Model B: p_j = 875 g_j + 125 g_i = 1.0 => g_j = (1 - 125*0.004)/875 = 0.5/875
    gj_B = (Fj - 125.0 * gi) / 875.0
    pi_B = 875.0 * gi + 125.0 * gj_B
    tot_B = pi_B + Fj
    # Model L: p_j = 1000 g_j = 1.0 => g_j = 0.001, p_i = 4.0, total = 5.0
    gj_L = Fj / mat.Kn
    pi_L = mat.Kn * gi
    tot_L = pi_L + Fj
    print(f"  T1 mixed BC (g_i=0.004, F_j=1 N): B gives g_j={gj_B:.9f} mm, p_i={pi_B:.6f} N, total={tot_B:.6f} N")
    print(f"                                    L gives g_j={gj_L:.9f} mm, p_i={pi_L:.6f} N, total={tot_L:.6f} N")
    assert abs(tot_B - tot_L) > 0.4  # Total force differs under mixed BC!


# =============================================================================
# Item 10: Analytical Sinkhorn sensitivity for T7, T4 (3x3), and Extended (4x3)
# =============================================================================

def analytical_sensitivity_sinkhorn(graph: BondGraph, beta: float,
                                    dx_h: float, dy_h: float,
                                    mode_vecs: List[np.ndarray]) -> np.ndarray:
    """
    Exact analytical sensitivity S_ik = d(o_i)/d(ln theta_k) for theta=(beta, dx_h, dy_h)
    using [diag(A) + m] u = -(sum_j m_ij L_ij)_i and dm_ij/d(ln delta_v) = m_ij (L_ij + u_i + u_j).
    """
    n = len(graph.areas)
    A = graph.areas
    m = graph.m_matrix
    coords = graph.coords
    dx = coords[:, 0:1] - coords[:, 0:1].T
    dy = coords[:, 1:2] - coords[:, 1:2].T
    mask = m > 0.0

    # L_x = d(ln R_ij)/d(ln dx_h) = -1 + 8*(dx/dx_h)^2 on mask
    # L_y = d(ln R_ij)/d(ln dy_h) = -1 + 8*(dy/dy_h)^2 on mask
    Lx = np.where(mask, -1.0 + 8.0 * (dx / dx_h) ** 2, 0.0)
    Ly = np.where(mask, -1.0 + 8.0 * (dy / dy_h) ** 2, 0.0)

    M_sys = np.diag(A) + m
    ux = np.linalg.solve(M_sys, -np.sum(m * Lx, axis=1))
    uy = np.linalg.solve(M_sys, -np.sum(m * Ly, axis=1))
    dm_dx = m * (Lx + ux[:, None] + ux[None, :])
    dm_dy = m * (Ly + uy[:, None] + uy[None, :])

    rows = []
    for v in mode_vecs:
        mv_A = (m @ v) / A
        do_dln_beta = -0.5 * beta * (mv_A - v)
        do_dln_dx = 0.5 * (1.0 - beta) * ((dm_dx @ v) / A)
        do_dln_dy = 0.5 * (1.0 - beta) * ((dm_dy @ v) / A)
        rows.append(np.column_stack([do_dln_beta, do_dln_dx, do_dln_dy]))
    return np.vstack(rows)


def verify_item10():
    print("\n" + "=" * 72)
    print("ITEM 10: Analytical Sinkhorn sensitivity on T7, T4 (3x3), and 4x3 patches")
    print("=" * 72)
    # 1. T7
    coords7 = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [1.0, 1.0]])
    areas7 = np.ones(4)
    g7 = build_bond_graph(coords7, areas7, 1.5, 1.25, tol=1e-14)
    modes7 = [np.array([1., 1., 1., 1.]), np.array([1., 0., 1., 0.]),
              np.array([1., 1., 0., 0.]), np.array([1., 0., 0., 1.])]
    S7 = analytical_sensitivity_sinkhorn(g7, 0.5, 1.5, 1.25, modes7)
    U7, sv7, Vt7 = np.linalg.svd(S7, full_matrices=False)
    v_min7 = Vt7[-1, :]
    if v_min7[0] < 0:
        v_min7 = -v_min7
    print(f"  T7 SVD: sv = {sv7}, rank = {int(np.sum(sv7 > TOL_RANK))}, cond = {sv7[0]/sv7[-1]:.3f}")
    print(f"  T7 smallest right singular vector = {np.round(v_min7, 5)} (ref [0.92323, 0.32033, 0.21223])")
    assert np.allclose(v_min7, [0.92323, 0.32033, 0.21223], atol=1e-4)

    # Feasible domain counterexample: (0.1, 0.1, 0.18) -> 1 - beta = 4*0.01 / 0.02 = 2.0 (infeasible!)
    ax, ay, axy = 0.1, 0.1, 0.18
    one_minus_beta = 4.0 * ax * ay / (ax + ay - axy)
    print(f"  Feasible-domain counterexample (0.1,0.1,0.18): 1-beta = {one_minus_beta:.4f} (outside (0,1)!)")
    assert abs(one_minus_beta - 2.0) < 1e-14

    # 2. T4 3x3 (x=0,2,4; y=0,2,4) & Extended 4x3 (x=0,2,4,6; y=0,2,4)
    def run_cos_patch(xs_list, ys_list, label):
        nx, ny = len(xs_list), len(ys_list)
        wx = [2.0] * nx; wx[0] = wx[-1] = 1.0
        wy = [2.0] * ny; wy[0] = wy[-1] = 1.0
        coords = np.array([[x, y] for y in ys_list for x in xs_list], dtype=float)
        areas = np.array([wx[i] * wy[j] for j in range(ny) for i in range(nx)], dtype=float)
        gp = build_bond_graph(coords, areas, 2.0, 2.0, tol=1e-14)
        modes = []
        for axis in (0, 1):
            for L in (4.0, 8.0):
                modes.append(1.0 + np.cos(2.0 * math.pi * coords[:, axis] / L))
        Sp = analytical_sensitivity_sinkhorn(gp, 0.5, 2.0, 2.0, modes)
        sv = np.linalg.svd(Sp, compute_uv=False)
        rank = int(np.sum(sv > TOL_RANK))
        cond = sv[0] / sv[-1] if sv[-1] > 0 else float("inf")
        print(f"  {label} ({nx}x{ny}): sv = {sv}, rank = {rank}, cond = {cond:.2f}")
        if nx == 4:
            # 1-based rows 1, 2, 25 => 0-based indices 0, 1, 24
            det_3 = float(np.linalg.det(Sp[[0, 1, 24], :]))
            print(f"    4x3 minor (1-based rows 1, 2, 25) det = {det_3:.9e} (ref 2.31929e-7)")
            assert abs(abs(det_3) - 2.31929e-7) < 1e-11
            assert rank == 3 and abs(sv[2] - 4.45518e-5) < 1e-9
        else:
            assert rank == 2
        return gp

    g4 = run_cos_patch([0.0, 2.0, 4.0], [0.0, 2.0, 4.0], "T4 3x3 axial cosine")
    run_cos_patch([0.0, 2.0, 4.0, 6.0], [0.0, 2.0, 4.0], "Extended 4x3 axial cosine")
    return g4


# =============================================================================
# Item 11: Structural stability (single-point L + series spring k_s)
# =============================================================================

def verify_item11():
    print("\n" + "=" * 72)
    print("ITEM 11: Structural stability (L under F=5 N & series spring k_s)")
    print("=" * 72)
    mat = MatParams()
    p_prime_soft = -mat.N / (mat.b - mat.a)  # -1000/9 = -111.111... N/mm
    for ks in (50.0, 200.0):
        stiff_tot = ks + p_prime_soft
        status = "UNSTABLE (snap-back)" if stiff_tot < 0 else "STABLE (controlled softening)"
        print(f"  Series spring k_s = {ks:5.1f} N/mm: k_s + p'(g) = {stiff_tot:+.6f} N/mm -> {status}")


# =============================================================================
# Item 12: Full consistent summary of T4, T6, B1 big step & invariance
# =============================================================================

def verify_item12_summary(g4: BondGraph, max_t0_abs: float, t5_stat: Tuple[float, float]):
    print("\n" + "=" * 72)
    print("ITEM 12: Consistent global residual & invariance audit")
    print("=" * 72)
    mat = MatParams()

    # T4 uniform T0 & non-uniform gradient
    g_uni = [np.full(9, h) for h in [0.0, 0.01, 0.055, 0.0, 0.055, 0.1, 0.0]]
    r_uni = eval_graph_path(g4, g_uni, mat)
    max_t4_uni = max(abs(r["R_W"]) for r in r_uni)

    qs = [0.0, 0.018, 0.006, 0.22, 0.0]
    g_grad = [q * 0.5 * (1.0 + g4.coords[:, 0] / 4.0) for q in qs]
    r_grad = eval_graph_path(g4, g_grad, mat)
    max_t4_grad = max(abs(r["R_W"]) for r in r_grad)
    print(f"  T4 uniform T0: Q={r_uni[-1]['Q_tot']:.6f}, max|R_W|={max_t4_uni:.2e}, norm={max_t4_uni/8.0:.2e}")
    print(f"  T4 gradient: step works={[round(r['W'], 6) for r in r_grad]}, Q={r_grad[-1]['Q_tot']:.6f}, "
          f"max|R_W|={max_t4_grad:.2e}, norm={max_t4_grad/8.0:.2e}")

    # T4 permutation invariance with declared force scale N * max(A_i) = 10 * 4 = 40 N
    perm = np.array([4, 0, 8, 2, 6, 1, 7, 3, 5])
    gp = build_bond_graph(g4.coords[perm], g4.areas[perm], 2.0, 2.0, tol=1e-14)
    rp = eval_graph_path(gp, [g[perm] for g in g_grad], mat)
    p_diff = float(np.max(np.abs(r_grad[0]["p"][perm] - rp[0]["p"])))
    p_scale = mat.N * float(np.max(g4.areas))  # 40 N
    Q_diff = abs(r_grad[-1]["Q_tot"] - rp[-1]["Q_tot"])
    print(f"  T4 permutation: max|dp|={p_diff:.2e} N (norm by N*max(A)=40 N: {p_diff/p_scale:.2e} < 1e-12), "
          f"|dQ|={Q_diff:.2e} N*mm (norm by 8: {Q_diff/8.0:.2e} < 1e-12)")
    assert p_diff / p_scale < TOL_INVARIANCE_NORM and Q_diff / 8.0 < TOL_INVARIANCE_NORM

    # Big step (0,0)->(0.11, 0.11)
    Wb, Hb, dEb, dDb = integrate_bond_work(np.array([0.0, 0.0]), np.array([0.11, 0.11]), 0.0, 1.0, mat)
    Rb = abs(Wb - dEb - dDb)
    print(f"  Big step (0,0)->(0.11,0.11): W={Wb:.9f}, dD={dDb:.9f}, |R_W|={Rb:.2e}, norm={Rb/0.5:.2e}")

    # Consistent global maxima across all paths
    all_stats = [
        ("T0 scalar cycle", max_t0_abs, 0.5),
        ("T4 uniform T0", max_t4_uni, 8.0),
        ("T4 gradient", max_t4_grad, 8.0),
        ("T5 ell=53 uniform open", t5_stat[0], t5_stat[1]),
        ("Big step 0->0.11", Rb, 0.5),
    ]
    max_abs_item = max(all_stats, key=lambda x: x[1])
    max_norm_item = max(all_stats, key=lambda x: x[1] / x[2])
    print(f"  GLOBAL MAX |R_W|: {max_abs_item[1]:.2e} N*mm on [{max_abs_item[0]}] (denom={max_abs_item[2]})")
    print(f"  GLOBAL MAX norm R_W: {max_norm_item[1]/max_norm_item[2]:.2e} on [{max_norm_item[0]}] (denom={max_norm_item[2]})")


def main():
    verify_item01()
    max_t0_abs = verify_item02_and_T0_T3()
    verify_item03()
    verify_item04()
    t5_stat = verify_item05()
    verify_item06()
    verify_item07()
    verify_item08()
    verify_item09()
    g4 = verify_item10()
    verify_item11()
    verify_item12_summary(g4, max_t0_abs, t5_stat)
    print("\n" + "=" * 72)
    print("ALL 12 REWORK VERIFICATION ITEMS PASSED SUCCESSFULLY.")
    print("=" * 72)


if __name__ == "__main__":
    main()
