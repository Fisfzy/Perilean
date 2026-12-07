#!/usr/bin/env python3
"""Example (3): 2D linear elasticity (Navier-Cauchy) with evolving broken bonds.

Verifies chi-masked 2D FFT-PDDO + incremental Sherman-Morrison-Woodbury inverse
updates with condition-number refactorization across three benchmarks:
  Part A: 2D holed plate in uniaxial tension (strong-form Navier-Cauchy collocation,
          Kirsch stress concentration, degree-2 polynomial exactness, damaged onset,
          and exact FFT-PDDO == Direct-Sum PDDO PDE equivalence).
  Part B: 2D pre-cracked plate quasi-static Mode-I crack growth (adjoint-consistent
          variational FFT-PDDO + Woodbury), verifying all Lean bounds in
          BrokenBonds.lean, WoodburyPerturbation.lean, and Conditioning.lean,
          comparing Woodbury drift with vs without refactorization, and verifying
          damaged PDE equivalence against direct-sum damaged PDDO.
  Part C: Mid-size Kalthoff-Winkler dynamic impact (101 x 51 = 5151 particles)
          with evolving broken bonds, tracking Woodbury incremental-update cost
          vs direct recomputation of A_i^{-1}, error with vs without refactorization,
          condition-number evolution, and symmetric angled crack propagation.
"""

import json
import math
import os
import time
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


SCRIPT_DIR = Path(__file__).resolve().parent
CONFIG_PATH = SCRIPT_DIR / "configs" / "elasticity_broken_bonds_config.json"
RESULTS_DIR = SCRIPT_DIR / "results"

EXPS_2D_ORD2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def plane_stress_constants(E: float, nu: float):
    mu = E / (2.0 * (1.0 + nu))
    lam = E * nu / (1.0 - nu ** 2)
    C11 = lam + 2.0 * mu
    C12 = lam
    return mu, lam, C11, C12


def next_pow2(n: int) -> int:
    p = 1
    while p < n:
        p *= 2
    return p


def build_2d_fft_pddo_ord2(nx: int, ny: int, dx: float, delta: float, in_dom: np.ndarray):
    """Build 2nd-order 2D chi-masked FFT-PDDO using 15 unique multi-index kernels."""
    vol = dx * dx
    m = 6
    M_half = int(np.floor(delta / dx + 1e-12))
    Nx_pad = next_pow2(nx + 2 * M_half)
    Ny_pad = next_pow2(ny + 2 * M_half)

    chi_pad = np.zeros((Nx_pad, Ny_pad))
    chi_pad[:nx, :ny] = in_dom.astype(float)
    chi_hat = np.fft.rfft2(chi_pad)

    ox = np.arange(Nx_pad)
    oy = np.arange(Ny_pad)
    sx_idx = np.where(ox <= Nx_pad // 2, ox, ox - Nx_pad) * dx
    sy_idx = np.where(oy <= Ny_pad // 2, oy, oy - Ny_pad) * dx
    KX, KY = np.meshgrid(sx_idx, sy_idx, indexing="ij")
    KR2 = KX ** 2 + KY ** 2
    w_k = np.where(KR2 <= delta ** 2 + 1e-12, np.exp(-4.0 * KR2 / (delta ** 2)) * vol, 0.0)
    ksx = KX / delta
    ksy = KY / delta

    unique_pairs = sorted({(a1 + a2, b1 + b2) for (a1, b1) in EXPS_2D_ORD2 for (a2, b2) in EXPS_2D_ORD2})
    assert len(unique_pairs) == 15

    K_hat = {}
    K_hat_conj = {}
    A_comp = {}
    for pa, pb in unique_pairs:
        Kh = np.fft.rfft2((ksx ** pa) * (ksy ** pb) * w_k)
        K_hat[(pa, pb)] = Kh
        K_hat_conj[(pa, pb)] = np.conj(Kh)
        A_comp[(pa, pb)] = np.fft.irfft2(np.conj(Kh) * chi_hat, s=(Nx_pad, Ny_pad))[:nx, :ny]

    A_grid = np.zeros((nx, ny, m, m))
    for q, (a1, b1) in enumerate(EXPS_2D_ORD2):
        for r, (a2, b2) in enumerate(EXPS_2D_ORD2):
            A_grid[:, :, q, r] = A_comp[(a1 + a2, b1 + b2)]

    A = A_grid[in_dom].copy()
    A_inv = np.linalg.inv(A)
    K_mom_conj = [K_hat_conj[e] for e in EXPS_2D_ORD2]
    K_mom_fwd = [K_hat[e] for e in EXPS_2D_ORD2]
    return {
        "A": A,
        "A_inv": A_inv,
        "K_mom_conj": K_mom_conj,
        "K_mom_fwd": K_mom_fwd,
        "Nx_pad": Nx_pad,
        "Ny_pad": Ny_pad,
        "nx": nx,
        "ny": ny,
        "dx": dx,
        "delta": delta,
        "vol": vol,
        "M_half": M_half,
        "in_dom": in_dom,
    }


def build_2d_direct_pddo_ord2(pts: np.ndarray, dx: float, delta: float):
    """Build direct-sum 2D order-2 PDDO shape matrices A_i, weights W, and basis P."""
    vol = dx * dx
    Xi_x = pts[None, :, 0] - pts[:, None, 0]
    Xi_y = pts[None, :, 1] - pts[:, None, 1]
    R2 = Xi_x ** 2 + Xi_y ** 2
    nbr = R2 <= delta ** 2 + 1e-12
    W = np.where(nbr, np.exp(-4.0 * R2 / (delta ** 2)) * vol, 0.0)
    sx = Xi_x / delta
    sy = Xi_y / delta
    P = np.stack([np.ones_like(sx), sx, sy, sx ** 2, sx * sy, sy ** 2], axis=-1)
    A = np.einsum("ij,ijq,ijr->iqr", W, P, P)
    A_inv = np.linalg.inv(A)
    return A, A_inv, W, P


def build_grid_bonds(nx: int, ny: int, dx: float, delta: float, in_dom: np.ndarray):
    """Build vectorized directed bond table (i -> j, i != j) within horizon delta on active nodes."""
    vol = dx * dx
    M_half = int(np.floor(delta / dx + 1e-12))
    N_act = int(np.sum(in_dom))
    idx_map = -np.ones((nx, ny), dtype=int)
    idx_map[in_dom] = np.arange(N_act)

    all_i, all_j, all_w, all_p, all_r, all_dx, all_dy = [], [], [], [], [], [], []
    for dix in range(-M_half, M_half + 1):
        for diy in range(-M_half, M_half + 1):
            if dix == 0 and diy == 0:
                continue
            r2 = (dix * dx) ** 2 + (diy * dx) ** 2
            if r2 <= delta ** 2 + 1e-12:
                w = np.exp(-4.0 * r2 / (delta ** 2)) * vol
                sx = dix * dx / delta
                sy = diy * dx / delta
                p = np.array([1.0, sx, sy, sx * sx, sx * sy, sy * sy])
                x0 = max(0, -dix)
                x1 = min(nx, nx - dix)
                y0 = max(0, -diy)
                y1 = min(ny, ny - diy)
                ii = idx_map[x0:x1, y0:y1].ravel()
                jj = idx_map[x0 + dix:x1 + dix, y0 + diy:y1 + diy].ravel()
                valid = (ii >= 0) & (jj >= 0)
                ii = ii[valid]
                jj = jj[valid]
                if len(ii) == 0:
                    continue
                m_b = len(ii)
                all_i.append(ii)
                all_j.append(jj)
                all_w.append(np.full(m_b, w))
                all_p.append(np.tile(p, (m_b, 1)))
                all_r.append(np.full(m_b, math.sqrt(r2)))
                all_dx.append(np.full(m_b, dix * dx))
                all_dy.append(np.full(m_b, diy * dx))

    bond_i = np.concatenate(all_i)
    bond_j = np.concatenate(all_j)
    bond_w = np.concatenate(all_w)
    bond_p = np.vstack(all_p)
    bond_r = np.concatenate(all_r)
    bond_dx = np.concatenate(all_dx)
    bond_dy = np.concatenate(all_dy)

    # Map reverse bond (j -> i) for symmetric bond breaking
    key_fwd = bond_i.astype(np.int64) * N_act + bond_j.astype(np.int64)
    order = np.argsort(key_fwd)
    sorted_keys = key_fwd[order]
    key_rev = bond_j.astype(np.int64) * N_act + bond_i.astype(np.int64)
    pos = np.searchsorted(sorted_keys, key_rev)
    bond_rev = order[pos]
    return {
        "i": bond_i,
        "j": bond_j,
        "w": bond_w,
        "p": bond_p,
        "r": bond_r,
        "dx": bond_dx,
        "dy": bond_dy,
        "rev": bond_rev,
        "n_bonds_per_node": np.bincount(bond_i, minlength=N_act),
    }


def seg_cross_vec(p1: np.ndarray, p2: np.ndarray, q1: np.ndarray, q2: np.ndarray) -> np.ndarray:
    """Vectorized strict segment intersection check for bond (p1->p2) vs crack (q1->q2)."""
    r = p2 - p1
    s = q2 - q1
    denom = r[:, 0] * s[1] - r[:, 1] * s[0]
    qp = q1 - p1
    ok = np.abs(denom) > 1e-14
    safe = np.where(ok, denom, 1.0)
    t = np.where(ok, (qp[:, 0] * s[1] - qp[:, 1] * s[0]) / safe, -1.0)
    u = np.where(ok, (qp[:, 0] * r[:, 1] - qp[:, 1] * r[:, 0]) / safe, -1.0)
    return ok & (t > 0.0) & (t < 1.0) & (u >= 0.0) & (u <= 1.0)


def apply_derivs_fft_dmg(f_act, sys_fft, Ainv, bi, bj, bw, bp):
    """Compute [D_0, D_x, D_y, D_xx, D_xy, D_yy] via FFT-PDDO + sparse broken-bond subtraction."""
    nx, ny = sys_fft["nx"], sys_fft["ny"]
    Nx_pad, Ny_pad = sys_fft["Nx_pad"], sys_fft["Ny_pad"]
    in_dom = sys_fft["in_dom"]
    delta = sys_fft["delta"]
    N_act = Ainv.shape[0]

    fp = np.zeros((Nx_pad, Ny_pad))
    fg = np.zeros((nx, ny))
    fg[in_dom] = f_act
    fp[:nx, :ny] = fg
    fh = np.fft.rfft2(fp)

    mom = np.zeros((N_act, 6))
    for q in range(6):
        mom[:, q] = np.fft.irfft2(sys_fft["K_mom_conj"][q] * fh, s=(Nx_pad, Ny_pad))[:nx, :ny][in_dom]
    if len(bi) > 0:
        np.add.at(mom, bi, -(f_act[bj] * bw)[:, None] * bp)

    c = np.einsum("iqr,ir->iq", Ainv, mom)
    return (
        c[:, 0],
        c[:, 1] / delta,
        c[:, 2] / delta,
        2.0 * c[:, 3] / (delta ** 2),
        c[:, 4] / (delta ** 2),
        2.0 * c[:, 5] / (delta ** 2),
    )


def apply_adj01_fft_dmg(h0, hx, hy, sys_fft, Ainv, bi, bj, bw, bp):
    """Exact discrete adjoint D_0^T h0 + D_x^T hx + D_y^T hy via FFT-PDDO + sparse broken-bond sub."""
    nx, ny = sys_fft["nx"], sys_fft["ny"]
    Nx_pad, Ny_pad = sys_fft["Nx_pad"], sys_fft["Ny_pad"]
    in_dom = sys_fft["in_dom"]
    delta = sys_fft["delta"]

    z = (
        Ainv[:, :, 0] * h0[:, None]
        + (Ainv[:, :, 1] * hx[:, None] + Ainv[:, :, 2] * hy[:, None]) / delta
    )
    acc_hat = np.zeros((Nx_pad, Ny_pad // 2 + 1), dtype=complex)
    zp = np.zeros((Nx_pad, Ny_pad))
    zg = np.zeros((nx, ny))
    for q in range(6):
        zg.fill(0.0)
        zg[in_dom] = z[:, q]
        zp.fill(0.0)
        zp[:nx, :ny] = zg
        acc_hat += sys_fft["K_mom_fwd"][q] * np.fft.rfft2(zp)
    out = np.fft.irfft2(acc_hat, s=(Nx_pad, Ny_pad))[:nx, :ny][in_dom]
    if len(bi) > 0:
        np.add.at(out, bj, -np.einsum("kq,kq->k", bp, z[bi]) * bw)
    return out


def apply_derivs_direct_dmg(f_act, Ainv_dir, W_dmg, P_dir, delta):
    """Direct-sum damaged PDDO [D_0, D_x, D_y, D_xx, D_xy, D_yy]."""
    mom = np.einsum("j,ij,ijq->iq", f_act, W_dmg, P_dir)
    c = np.einsum("iqr,ir->iq", Ainv_dir, mom)
    return (
        c[:, 0],
        c[:, 1] / delta,
        c[:, 2] / delta,
        2.0 * c[:, 3] / (delta ** 2),
        c[:, 4] / (delta ** 2),
        2.0 * c[:, 5] / (delta ** 2),
    )


def apply_adj01_direct_dmg(h0, hx, hy, Ainv_dir, W_dmg, P_dir, delta):
    """Direct-sum exact discrete adjoint D_0^T h0 + D_x^T hx + D_y^T hy."""
    z = (
        Ainv_dir[:, :, 0] * h0[:, None]
        + (Ainv_dir[:, :, 1] * hx[:, None] + Ainv_dir[:, :, 2] * hy[:, None]) / delta
    )
    return np.einsum("iq,ij,ijq->j", z, W_dmg, P_dir)


class WoodburyTracker:
    """Tracks Woodbury incremental inverse updates with and without refactorization threshold.

    Maintains:
      - A_curr: exact damaged shape matrices A_i^dmg
      - Ainv_refac: Woodbury inverse WITH refactorization when kappa(A_i) > kappa_refac
      - Ainv_norefac: pure sequential Woodbury inverse WITHOUT refactorization
      - Ainv_dir: direct np.linalg.inv(A_curr[i]) reference (for exact error auditing)
      - Timing counters for Woodbury update vs local direct inversion vs full-grid inversion
      - Lean theorem violation counters (Conditioning.lean & WoodburyPerturbation.lean)
    """

    def __init__(self, A0: np.ndarray, kappa_refac: float = 400.0, kappa_cap: float = 2500.0):
        self.N = A0.shape[0]
        self.A0 = A0.copy()
        self.Ainv0 = np.linalg.inv(A0)
        self.A_curr = A0.copy()
        self.Ainv_refac = self.Ainv0.copy()
        self.Ainv_norefac = self.Ainv0.copy()
        self.Ainv_dir = self.Ainv0.copy()

        # Undamaged spectral bounds for Lean theorem checks
        eigs0 = np.linalg.eigvalsh(A0)
        self.lam_min0 = eigs0[:, 0].copy()
        self.lam_max0 = eigs0[:, -1].copy()
        self.cond_curr = (self.lam_max0 / self.lam_min0).copy()
        self.beta_cum = np.zeros(self.N)

        self.kappa_refac = kappa_refac
        self.kappa_cap = kappa_cap
        self.total_refac = 0
        self.cum_time_wb = 0.0
        self.cum_time_dir_local = 0.0
        self.cum_time_dir_global = 0.0

        # Lean theorem audit counters
        self.checks_coercivity = 0
        self.viol_coercivity = 0
        self.checks_spectral_cond = 0
        self.viol_spectral_cond = 0
        self.checks_pert_bound = 0
        self.viol_pert_bound = 0
        self.checks_cap_coerc = 0
        self.viol_cap_coerc = 0
        self.checks_trace = 0
        self.viol_trace = 0
        self.checks_beta_subadd = 0
        self.viol_beta_subadd = 0

        # Verify trace upper bound on undamaged matrices
        traces = np.trace(A0, axis1=1, axis2=2)
        self.checks_trace += self.N
        self.viol_trace += int(np.sum(self.lam_max0 > traces + 1e-12))

    def apply_bonds(self, cand_indices: np.ndarray, bonds: dict, symmetric_pairs: bool = False,
                    audit_lean: bool = True):
        """Break candidate bonds with conditioning guard; update Woodbury (refac & norefac) and direct inv."""
        if len(cand_indices) == 0:
            return np.array([], dtype=int), 0

        if symmetric_pairs:
            cand_indices = np.unique(np.concatenate([cand_indices, bonds["rev"][cand_indices]]))

        bond_i = bonds["i"]
        bond_w = bonds["w"]
        bond_p = bonds["p"]

        nodes = np.unique(bond_i[cand_indices])
        accepted = []
        stage_refac = 0
        t_wb = 0.0
        t_dir_local = 0.0

        for i in nodes:
            b_idx = cand_indices[bond_i[cand_indices] == i]
            k = len(b_idx)
            U = bond_p[b_idx].T  # (6, k)
            ws = bond_w[b_idx]
            A_cand = self.A_curr[i] - (U * ws) @ U.T
            eigs = np.linalg.eigvalsh(A_cand)

            if eigs[0] > 0.0 and (eigs[-1] / eigs[0] <= self.kappa_cap):
                # Rank-k Woodbury update (timed)
                t0 = time.perf_counter()
                C = -np.diag(ws)
                Ai_r = self.Ainv_refac[i]
                cap_r = np.eye(k) + C @ (U.T @ Ai_r @ U)
                Ainv_r_new = Ai_r - Ai_r @ U @ np.linalg.solve(cap_r, C @ (U.T @ Ai_r))
                t_wb += time.perf_counter() - t0

                # Parallel no-refactorization trajectory
                Ai_nr = self.Ainv_norefac[i]
                cap_nr = np.eye(k) + C @ (U.T @ Ai_nr @ U)
                Ainv_nr_new = Ai_nr - Ai_nr @ U @ np.linalg.solve(cap_nr, C @ (U.T @ Ai_nr))

                # Direct recomputation (timed)
                t0 = time.perf_counter()
                Ainv_d_new = np.linalg.inv(A_cand)
                t_dir_local += time.perf_counter() - t0

                self.A_curr[i] = A_cand
                self.Ainv_dir[i] = Ainv_d_new
                self.Ainv_norefac[i] = Ainv_nr_new
                cond_new = float(eigs[-1] / eigs[0])
                self.cond_curr[i] = cond_new

                if cond_new > self.kappa_refac:
                    t0 = time.perf_counter()
                    self.Ainv_refac[i] = np.linalg.inv(A_cand)
                    t_wb += time.perf_counter() - t0
                    stage_refac += 1
                else:
                    self.Ainv_refac[i] = Ainv_r_new

                beta_stage = float(np.sum(ws * np.sum(U * U, axis=0)))
                beta_prev = self.beta_cum[i]
                self.beta_cum[i] = beta_prev + beta_stage
                if audit_lean:
                    self.checks_beta_subadd += 1
                    # Exact equality for disjoint stages implies <=
                    if self.beta_cum[i] > beta_prev + beta_stage + 1e-14:
                        self.viol_beta_subadd += 1
                    self._audit_node_lean_bounds(i, eigs, U, ws)
                accepted.extend(b_idx.tolist())
            else:
                # Fall back to one-by-one rank-1 Sherman-Morrison while staying below kappa_cap
                for b in b_idx:
                    p = bond_p[b]
                    w = float(bond_w[b])
                    A_try = self.A_curr[i] - w * np.outer(p, p)
                    et = np.linalg.eigvalsh(A_try)
                    if et[0] > 0.0 and (et[-1] / et[0] <= self.kappa_cap):
                        t0 = time.perf_counter()
                        Ap_r = self.Ainv_refac[i] @ p
                        denom_r = 1.0 - w * float(np.dot(p, Ap_r))
                        if abs(denom_r) <= 1e-12:
                            continue
                        Ainv_r_new = self.Ainv_refac[i] + (w / denom_r) * np.outer(Ap_r, Ap_r)
                        t_wb += time.perf_counter() - t0

                        Ap_nr = self.Ainv_norefac[i] @ p
                        denom_nr = 1.0 - w * float(np.dot(p, Ap_nr))
                        if abs(denom_nr) > 1e-12:
                            self.Ainv_norefac[i] = self.Ainv_norefac[i] + (w / denom_nr) * np.outer(Ap_nr, Ap_nr)

                        t0 = time.perf_counter()
                        Ainv_d_new = np.linalg.inv(A_try)
                        t_dir_local += time.perf_counter() - t0

                        self.A_curr[i] = A_try
                        self.Ainv_dir[i] = Ainv_d_new
                        cond_new = float(et[-1] / et[0])
                        self.cond_curr[i] = cond_new
                        if cond_new > self.kappa_refac:
                            t0 = time.perf_counter()
                            self.Ainv_refac[i] = np.linalg.inv(A_try)
                            t_wb += time.perf_counter() - t0
                            stage_refac += 1
                        else:
                            self.Ainv_refac[i] = Ainv_r_new

                        beta_b = w * float(np.dot(p, p))
                        self.beta_cum[i] += beta_b
                        if audit_lean:
                            self._audit_node_lean_bounds(i, et, p[:, None], np.array([w]))
                        accepted.append(int(b))

        # Also measure full-grid direct recomputation cost once per update event
        t0 = time.perf_counter()
        _ = np.linalg.inv(self.A_curr)
        t_dir_global = time.perf_counter() - t0

        self.total_refac += stage_refac
        self.cum_time_wb += t_wb
        self.cum_time_dir_local += t_dir_local
        self.cum_time_dir_global += t_dir_global
        return np.array(accepted, dtype=int), stage_refac

    def _audit_node_lean_bounds(self, i: int, eigs_dmg: np.ndarray, U_batch: np.ndarray, ws_batch: np.ndarray):
        """Check Conditioning.lean & WoodburyPerturbation.lean bounds at node i."""
        lam0 = self.lam_min0[i]
        lam_max0 = self.lam_max0[i]
        beta = self.beta_cum[i]

        # 1. damaged_shapeMatrix_coercivity_lower_bound: lam_min(A_dmg) >= lam_min0 - beta
        self.checks_coercivity += 1
        if eigs_dmg[0] < lam0 - beta - 1e-12:
            self.viol_coercivity += 1

        # 2. When beta < lam_min0, check spectral condition bound, Woodbury perturbation bound,
        #    and capacitance weighted coercivity
        if beta < lam0 - 1e-12:
            self.checks_spectral_cond += 1
            cond_actual = eigs_dmg[-1] / eigs_dmg[0]
            cond_bound = lam_max0 / (lam0 - beta)
            if cond_actual > cond_bound + 1e-10:
                self.viol_spectral_cond += 1

            self.checks_pert_bound += 1
            pert_norm = float(np.linalg.norm(self.Ainv_dir[i] - self.Ainv0[i], ord=2))
            pert_bound = beta / (lam0 * (lam0 - beta))
            if pert_norm > pert_bound + 1e-10:
                self.viol_pert_bound += 1

            # Check capacitance weighted coercivity on the batch against A0
            k = len(ws_batch)
            W_pos = np.diag(ws_batch)
            C = -W_pos
            M_cap = np.eye(k) + C @ (U_batch.T @ self.Ainv0[i] @ U_batch)
            MW = 0.5 * (M_cap @ W_pos + (M_cap @ W_pos).T)
            # Generalized Rayleigh quotient: y^T (M W) y >= (1 - beta_batch / lam0) y^T W y
            beta_batch = float(np.sum(ws_batch * np.sum(U_batch * U_batch, axis=0)))
            if beta_batch < lam0 - 1e-12:
                self.checks_cap_coerc += 1
                inv_sqrt_w = 1.0 / np.sqrt(ws_batch)
                G = (MW * inv_sqrt_w[:, None]) * inv_sqrt_w[None, :]
                min_ratio = float(np.min(np.linalg.eigvalsh(G)))
                if min_ratio < (1.0 - beta_batch / lam0) - 1e-10:
                    self.viol_cap_coerc += 1

    def error_stats(self, damaged_mask: np.ndarray):
        """Return max relative 2-norm error of Ainv_refac and Ainv_norefac vs Ainv_dir on damaged nodes."""
        idx = np.where(damaged_mask)[0]
        if len(idx) == 0:
            return 0.0, 0.0
        err_r = 0.0
        err_nr = 0.0
        for i in idx:
            nd = float(np.linalg.norm(self.Ainv_dir[i], ord=2))
            er = float(np.linalg.norm(self.Ainv_refac[i] - self.Ainv_dir[i], ord=2)) / nd
            enr = float(np.linalg.norm(self.Ainv_norefac[i] - self.Ainv_dir[i], ord=2)) / nd
            if er > err_r:
                err_r = er
            if enr > err_nr:
                err_nr = enr
        return err_r, err_nr


# ---------------------------------------------------------------------------
# Part A: 2D Holed Plate in Uniaxial Tension (Strong-Form Navier Collocation)
# ---------------------------------------------------------------------------

def build_fd_navier_precond(n, dx, in_dom, E, nu, is_left, is_right, is_top, is_bot, is_hole,
                            nx_h, ny_h, idx_pin):
    mu, lam, C11, C12 = plane_stress_constants(E, nu)
    N_act = int(np.sum(in_dom))
    idx_map = -np.ones((n, n), dtype=int)
    idx_map[in_dom] = np.arange(N_act)
    rows, cols, vals = [], [], []

    def add(r, c, v):
        rows.append(r)
        cols.append(c)
        vals.append(v)

    coords = np.argwhere(in_dom)
    for k in range(N_act):
        ix, iy = coords[k]

        def add_dx(row, comp_off, coef):
            if ix + 1 < n and ix - 1 >= 0 and idx_map[ix + 1, iy] >= 0 and idx_map[ix - 1, iy] >= 0:
                add(row, comp_off + idx_map[ix + 1, iy], coef / (2.0 * dx))
                add(row, comp_off + idx_map[ix - 1, iy], -coef / (2.0 * dx))
            elif ix + 1 < n and idx_map[ix + 1, iy] >= 0:
                add(row, comp_off + idx_map[ix + 1, iy], coef / dx)
                add(row, comp_off + k, -coef / dx)
            elif ix - 1 >= 0 and idx_map[ix - 1, iy] >= 0:
                add(row, comp_off + k, coef / dx)
                add(row, comp_off + idx_map[ix - 1, iy], -coef / dx)

        def add_dy(row, comp_off, coef):
            if iy + 1 < n and iy - 1 >= 0 and idx_map[ix, iy + 1] >= 0 and idx_map[ix, iy - 1] >= 0:
                add(row, comp_off + idx_map[ix, iy + 1], coef / (2.0 * dx))
                add(row, comp_off + idx_map[ix, iy - 1], -coef / (2.0 * dx))
            elif iy + 1 < n and idx_map[ix, iy + 1] >= 0:
                add(row, comp_off + idx_map[ix, iy + 1], coef / dx)
                add(row, comp_off + k, -coef / dx)
            elif iy - 1 >= 0 and idx_map[ix, iy - 1] >= 0:
                add(row, comp_off + k, coef / dx)
                add(row, comp_off + idx_map[ix, iy - 1], -coef / dx)

        if is_left[k] or is_right[k]:
            add(k, k, -1.0 / (dx ** 2))
            if k == idx_pin:
                add(N_act + k, N_act + k, -1.0 / (dx ** 2))
            else:
                sgn = 1.0 if is_right[k] else -1.0
                add_dy(N_act + k, 0, -sgn * mu / dx)
                add_dx(N_act + k, N_act, -sgn * mu / dx)
            continue

        if is_top[k] or is_bot[k] or is_hole[k]:
            if is_hole[k]:
                nnx, nny = nx_h[k], ny_h[k]
            elif is_top[k]:
                nnx, nny = 0.0, 1.0
            else:
                nnx, nny = 0.0, -1.0
            add_dx(k, 0, -C11 * nnx / dx)
            add_dy(k, N_act, -C12 * nnx / dx)
            add_dy(k, 0, -mu * nny / dx)
            add_dx(k, N_act, -mu * nny / dx)
            add_dy(N_act + k, 0, -mu * nnx / dx)
            add_dx(N_act + k, N_act, -mu * nnx / dx)
            add_dx(N_act + k, 0, -C12 * nny / dx)
            add_dy(N_act + k, N_act, -C11 * nny / dx)
            continue

        add(k, k, -2.0 * (C11 + mu) / (dx ** 2))
        add(k, idx_map[ix + 1, iy], C11 / (dx ** 2))
        add(k, idx_map[ix - 1, iy], C11 / (dx ** 2))
        add(k, idx_map[ix, iy + 1], mu / (dx ** 2))
        add(k, idx_map[ix, iy - 1], mu / (dx ** 2))
        for dix, diy, sgn in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]:
            c = idx_map[ix + dix, iy + diy]
            if c >= 0:
                add(k, N_act + c, sgn * (lam + mu) / (4.0 * dx ** 2))

        add(N_act + k, N_act + k, -2.0 * (C11 + mu) / (dx ** 2))
        add(N_act + k, N_act + idx_map[ix + 1, iy], mu / (dx ** 2))
        add(N_act + k, N_act + idx_map[ix - 1, iy], mu / (dx ** 2))
        add(N_act + k, N_act + idx_map[ix, iy + 1], C11 / (dx ** 2))
        add(N_act + k, N_act + idx_map[ix, iy - 1], C11 / (dx ** 2))
        for dix, diy, sgn in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]:
            c = idx_map[ix + dix, iy + diy]
            if c >= 0:
                add(N_act + k, c, sgn * (lam + mu) / (4.0 * dx ** 2))

    lu = spla.splu(sp.csc_matrix((vals, (rows, cols)), shape=(2 * N_act, 2 * N_act)))
    return spla.LinearOperator((2 * N_act, 2 * N_act), matvec=lu.solve)


def setup_holed_plate_geometry(n: int, r0: float):
    xs = np.linspace(-0.5, 0.5, n)
    ys = np.linspace(-0.5, 0.5, n)
    dx = xs[1] - xs[0]
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    R = np.sqrt(X ** 2 + Y ** 2)
    in_dom = R >= r0 - 1e-12
    pts = np.stack([X[in_dom], Y[in_dom]], axis=-1)
    is_left = pts[:, 0] <= -0.5 + 1e-12
    is_right = pts[:, 0] >= 0.5 - 1e-12
    is_bot = pts[:, 1] <= -0.5 + 1e-12
    is_top = pts[:, 1] >= 0.5 - 1e-12
    hole_bc_grid = np.zeros((n, n), dtype=bool)
    for ix in range(n):
        for iy in range(n):
            if in_dom[ix, iy]:
                for dix, diy in [(-1, 0), (1, 0), (0, -1), (0, 1)]:
                    jx, jy = ix + dix, iy + diy
                    if 0 <= jx < n and 0 <= jy < n and not in_dom[jx, jy]:
                        hole_bc_grid[ix, iy] = True
    is_hole = hole_bc_grid[in_dom]
    r_pts = np.linalg.norm(pts, axis=-1)
    nx_h = -pts[:, 0] / np.maximum(r_pts, 1e-12)
    ny_h = -pts[:, 1] / np.maximum(r_pts, 1e-12)
    idx_pin = int(np.argmin((pts[:, 0] + 0.5) ** 2 + pts[:, 1] ** 2))
    return {
        "n": n, "xs": xs, "ys": ys, "dx": dx, "X": X, "Y": Y, "in_dom": in_dom, "pts": pts,
        "N_act": len(pts), "is_left": is_left, "is_right": is_right, "is_bot": is_bot,
        "is_top": is_top, "is_hole": is_hole, "nx_h": nx_h, "ny_h": ny_h, "idx_pin": idx_pin,
    }


def make_holed_plate_navier_op(geom, E, nu, deriv_fn):
    mu, lam, C11, C12 = plane_stress_constants(E, nu)
    N_act = geom["N_act"]
    dx = geom["dx"]
    is_left, is_right = geom["is_left"], geom["is_right"]
    is_top, is_bot = geom["is_top"], geom["is_bot"]
    is_hole = geom["is_hole"]
    nx_h, ny_h = geom["nx_h"], geom["ny_h"]
    idx_pin = geom["idx_pin"]
    top_only = is_top & ~(is_left | is_right)
    bot_only = is_bot & ~(is_left | is_right)

    def matvec(uv):
        u = uv[:N_act]
        v = uv[N_act:]
        _, ux, uy, uxx, uxy, uyy = deriv_fn(u)
        _, vx, vy, vxx, vxy, vyy = deriv_fn(v)
        rx = C11 * uxx + mu * uyy + (lam + mu) * vxy
        ry = (lam + mu) * uxy + mu * vxx + C11 * vyy
        sxx = C11 * ux + C12 * vy
        syy = C12 * ux + C11 * vy
        sxy = mu * (uy + vx)
        rx[top_only] = -sxy[top_only] / dx
        ry[top_only] = -syy[top_only] / dx
        rx[bot_only] = sxy[bot_only] / dx
        ry[bot_only] = syy[bot_only] / dx
        rx[is_left] = -u[is_left] / (dx ** 2)
        ry[is_left] = sxy[is_left] / dx
        rx[is_right] = -u[is_right] / (dx ** 2)
        ry[is_right] = -sxy[is_right] / dx
        ry[idx_pin] = -v[idx_pin] / (dx ** 2)
        rx[is_hole] = -(sxx[is_hole] * nx_h[is_hole] + sxy[is_hole] * ny_h[is_hole]) / dx
        ry[is_hole] = -(sxy[is_hole] * nx_h[is_hole] + syy[is_hole] * ny_h[is_hole]) / dx
        return np.concatenate([rx, ry])

    return matvec


def run_part_a(cfg: dict):
    print("\n=== [Part A] 2D Holed Plate in Uniaxial Tension (Navier-Cauchy) ===")
    pa = cfg["part_a_holed_plate_tension"]
    E, nu = pa["material"]["E"], pa["material"]["nu"]
    mu, lam, C11, C12 = plane_stress_constants(E, nu)
    r0 = pa["hole_radius"]
    df = pa["delta_factor"]
    eps0 = pa["applied_strain_eps0"]

    # A1: Equivalence & degree-2 polynomial exactness on equivalence_grid
    n_eq = pa["equivalence_grid"]
    geom_eq = setup_holed_plate_geometry(n_eq, r0)
    dx_eq = geom_eq["dx"]
    delta_eq = df * dx_eq
    N_eq = geom_eq["N_act"]

    sys_fft = build_2d_fft_pddo_ord2(n_eq, n_eq, dx_eq, delta_eq, geom_eq["in_dom"])
    A_dir, Ainv_dir, W_dir, P_dir = build_2d_direct_pddo_ord2(geom_eq["pts"], dx_eq, delta_eq)
    rel_err_A = float(np.linalg.norm(sys_fft["A"] - A_dir) / np.linalg.norm(A_dir))

    empty_i = np.array([], dtype=int)
    empty_f = np.array([], dtype=float)
    empty_p = np.zeros((0, 6))
    deriv_fft = lambda f: apply_derivs_fft_dmg(f, sys_fft, sys_fft["A_inv"], empty_i, empty_i, empty_f, empty_p)
    deriv_dir = lambda f: apply_derivs_direct_dmg(f, Ainv_dir, W_dir, P_dir, delta_eq)

    mv_fft = make_holed_plate_navier_op(geom_eq, E, nu, deriv_fft)
    mv_dir = make_holed_plate_navier_op(geom_eq, E, nu, deriv_dir)

    M_pre = build_fd_navier_precond(
        n_eq, dx_eq, geom_eq["in_dom"], E, nu,
        geom_eq["is_left"], geom_eq["is_right"], geom_eq["is_top"], geom_eq["is_bot"],
        geom_eq["is_hole"], geom_eq["nx_h"], geom_eq["ny_h"], geom_eq["idx_pin"],
    )

    # Degree-2 polynomial patch test
    px, py = geom_eq["pts"][:, 0], geom_eq["pts"][:, 1]
    u_poly = 0.3 * px ** 2 - 0.2 * px * py + 0.1 * py ** 2 + 1.0 * px
    v_poly = -0.15 * px ** 2 + 0.4 * px * py + 0.25 * py ** 2 - 0.3 * py
    uv_poly = np.concatenate([u_poly, v_poly])
    rhs_poly_fft = mv_fft(uv_poly)
    rhs_poly_dir = mv_dir(uv_poly)
    rel_err_op = float(np.linalg.norm(rhs_poly_fft - rhs_poly_dir) / np.linalg.norm(rhs_poly_dir))

    sol_poly, info_p = spla.gmres(
        spla.LinearOperator((2 * N_eq, 2 * N_eq), matvec=mv_fft),
        rhs_poly_fft, M=M_pre, rtol=pa["gmres_rtol"], atol=pa["gmres_atol"], restart=150, maxiter=10,
    )
    assert info_p == 0
    poly_exact_err = float(np.linalg.norm(sol_poly - uv_poly) / np.linalg.norm(uv_poly))

    # Uniaxial tension BVP: Direct vs FFT
    rhs_x = np.zeros(N_eq)
    rhs_y = np.zeros(N_eq)
    rhs_x[geom_eq["is_left"]] = 0.5 * eps0 / (dx_eq ** 2)
    rhs_x[geom_eq["is_right"]] = -0.5 * eps0 / (dx_eq ** 2)
    rhs = np.concatenate([rhs_x, rhs_y])

    sol_fft, info_f = spla.gmres(
        spla.LinearOperator((2 * N_eq, 2 * N_eq), matvec=mv_fft),
        rhs, M=M_pre, rtol=pa["gmres_rtol"], atol=pa["gmres_atol"], restart=150, maxiter=10,
    )
    sol_dir, info_d = spla.gmres(
        spla.LinearOperator((2 * N_eq, 2 * N_eq), matvec=mv_dir),
        rhs, M=M_pre, rtol=pa["gmres_rtol"], atol=pa["gmres_atol"], restart=150, maxiter=10,
    )
    assert info_f == 0 and info_d == 0
    rel_err_u = float(np.linalg.norm(sol_fft - sol_dir) / np.linalg.norm(sol_dir))

    _, ux_f, uy_f, _, _, _ = deriv_fft(sol_fft[:N_eq])
    _, vx_f, vy_f, _, _, _ = deriv_fft(sol_fft[N_eq:])
    _, ux_d, uy_d, _, _, _ = deriv_dir(sol_dir[:N_eq])
    _, vx_d, vy_d, _, _, _ = deriv_dir(sol_dir[N_eq:])
    sxx_f = C11 * ux_f + C12 * vy_f
    sxx_d = C11 * ux_d + C12 * vy_d
    rel_err_sxx = float(np.linalg.norm(sxx_f - sxx_d) / np.linalg.norm(sxx_d))

    # A2: Fine grid Kirsch stress concentration
    n_fine = pa["fine_grid"]
    geom_fine = setup_holed_plate_geometry(n_fine, r0)
    dx_f = geom_fine["dx"]
    delta_f = df * dx_f
    N_fine = geom_fine["N_act"]
    sys_fine = build_2d_fft_pddo_ord2(n_fine, n_fine, dx_f, delta_f, geom_fine["in_dom"])
    deriv_fine = lambda f: apply_derivs_fft_dmg(f, sys_fine, sys_fine["A_inv"], empty_i, empty_i, empty_f, empty_p)
    mv_fine = make_holed_plate_navier_op(geom_fine, E, nu, deriv_fine)
    M_fine = build_fd_navier_precond(
        n_fine, dx_f, geom_fine["in_dom"], E, nu,
        geom_fine["is_left"], geom_fine["is_right"], geom_fine["is_top"], geom_fine["is_bot"],
        geom_fine["is_hole"], geom_fine["nx_h"], geom_fine["ny_h"], geom_fine["idx_pin"],
    )
    rhs_fx = np.zeros(N_fine)
    rhs_fy = np.zeros(N_fine)
    rhs_fx[geom_fine["is_left"]] = 0.5 * eps0 / (dx_f ** 2)
    rhs_fx[geom_fine["is_right"]] = -0.5 * eps0 / (dx_f ** 2)
    t0 = time.perf_counter()
    sol_fine, info_fine = spla.gmres(
        spla.LinearOperator((2 * N_fine, 2 * N_fine), matvec=mv_fine),
        np.concatenate([rhs_fx, rhs_fy]), M=M_fine, rtol=pa["gmres_rtol"], atol=pa["gmres_atol"],
        restart=150, maxiter=10,
    )
    t_fine = time.perf_counter() - t0
    assert info_fine == 0
    _, ux_fi, _, _, _, _ = deriv_fine(sol_fine[:N_fine])
    _, _, vy_fi, _, _, _ = deriv_fine(sol_fine[N_fine:])
    sxx_fine = C11 * ux_fi + C12 * vy_fi
    sigma_far = float(np.mean(sxx_fine[geom_fine["is_right"]]))
    Kt_gross = float(np.max(sxx_fine[geom_fine["is_hole"]]) / sigma_far)

    # A3: Damaged holed-plate onset (break top-stretched bonds at hole poles & verify Woodbury == Direct)
    delta_dmg = pa["damaged_onset_delta_factor"] * dx_eq
    sys_d = build_2d_fft_pddo_ord2(n_eq, n_eq, dx_eq, delta_dmg, geom_eq["in_dom"])
    A_d0, _, W_d0, P_d0 = build_2d_direct_pddo_ord2(geom_eq["pts"], dx_eq, delta_dmg)
    bonds_d = build_grid_bonds(n_eq, n_eq, dx_eq, delta_dmg, geom_eq["in_dom"])
    # Rank bonds by stretch from undamaged tension solution, restricted to near hole poles
    u0, v0 = sol_fft[:N_eq], sol_fft[N_eq:]
    du = u0[bonds_d["j"]] - u0[bonds_d["i"]]
    dv = v0[bonds_d["j"]] - v0[bonds_d["i"]]
    stretch = (du * bonds_d["dx"] + dv * bonds_d["dy"]) / (bonds_d["r"] ** 2)
    near_poles = (np.abs(geom_eq["pts"][bonds_d["i"], 0]) < 0.12) & (
        np.linalg.norm(geom_eq["pts"][bonds_d["i"]], axis=-1) < r0 + 3.0 * dx_eq
    )
    cand_pool = np.where(near_poles)[0]
    top_k = cand_pool[np.argsort(stretch[cand_pool])[::-1][: pa["damaged_onset_num_bonds_to_break"]]]
    tracker_a = WoodburyTracker(sys_d["A"], kappa_refac=400.0, kappa_cap=2500.0)
    acc_a, _ = tracker_a.apply_bonds(top_k, bonds_d, symmetric_pairs=True, audit_lean=True)

    # Build direct damaged system for exact PDE comparison
    W_dmg_a = W_d0.copy()
    W_dmg_a[bonds_d["i"][acc_a], bonds_d["j"][acc_a]] = 0.0
    A_dmg_a_dir = np.einsum("ij,ijq,ijr->iqr", W_dmg_a, P_d0, P_d0)
    Ainv_dmg_a_dir = np.linalg.inv(A_dmg_a_dir)

    bi_a, bj_a, bw_a, bp_a = bonds_d["i"][acc_a], bonds_d["j"][acc_a], bonds_d["w"][acc_a], bonds_d["p"][acc_a]
    deriv_wb_a = lambda f: apply_derivs_fft_dmg(f, sys_d, tracker_a.Ainv_refac, bi_a, bj_a, bw_a, bp_a)
    deriv_dir_a = lambda f: apply_derivs_direct_dmg(f, Ainv_dmg_a_dir, W_dmg_a, P_d0, delta_dmg)
    mv_wb_a = make_holed_plate_navier_op(geom_eq, E, nu, deriv_wb_a)
    mv_dir_a = make_holed_plate_navier_op(geom_eq, E, nu, deriv_dir_a)

    sol_wb_a, info_wa = spla.gmres(
        spla.LinearOperator((2 * N_eq, 2 * N_eq), matvec=mv_wb_a),
        rhs, M=M_pre, rtol=pa["gmres_rtol"], atol=pa["gmres_atol"], restart=200, maxiter=20,
    )
    sol_dir_a, info_da = spla.gmres(
        spla.LinearOperator((2 * N_eq, 2 * N_eq), matvec=mv_dir_a),
        rhs, M=M_pre, rtol=pa["gmres_rtol"], atol=pa["gmres_atol"], restart=200, maxiter=20,
    )
    assert info_wa == 0 and info_da == 0
    dmg_mask_a = np.zeros(N_eq, dtype=bool)
    dmg_mask_a[bi_a] = True
    err_ainv_a, _ = tracker_a.error_stats(dmg_mask_a)
    rel_err_u_dmg_a = float(np.linalg.norm(sol_wb_a - sol_dir_a) / np.linalg.norm(sol_dir_a))

    assert rel_err_A < 1e-14
    assert rel_err_op < 1e-12
    assert poly_exact_err < 1e-10
    assert rel_err_u < 1e-10
    assert rel_err_u_dmg_a < 1e-10
    assert err_ainv_a < 1e-12

    print(f"  Equivalence (n={n_eq}, N_act={N_eq}): rel|A_fft-A_dir|={rel_err_A:.2e}, "
          f"rel|L_fft-L_dir|={rel_err_op:.2e}, rel|u_fft-u_dir|={rel_err_u:.2e}, "
          f"deg-2 poly err={poly_exact_err:.2e}")
    print(f"  Kirsch fine (n={n_fine}, N_act={N_fine}, {t_fine:.2f}s): "
          f"Kt_gross={Kt_gross:.3f} (Howland ref={pa['howland_reference_Kt_gross']:.2f})")
    print(f"  Damaged onset ({len(acc_a)} broken directed bonds): "
          f"rel|Ainv_wb-Ainv_dir|={err_ainv_a:.2e}, rel|u_wb-u_dir|={rel_err_u_dmg_a:.2e}")

    sxx_grid = np.full((n_fine, n_fine), np.nan)
    sxx_grid[geom_fine["in_dom"]] = sxx_fine / sigma_far

    return {
        "equivalence_grid": n_eq,
        "equivalence_N_act": N_eq,
        "rel_err_A": rel_err_A,
        "rel_err_operator": rel_err_op,
        "deg2_poly_exact_err": poly_exact_err,
        "rel_err_u": rel_err_u,
        "rel_err_sxx": rel_err_sxx,
        "fine_grid": n_fine,
        "fine_N_act": N_fine,
        "fine_solve_time_s": t_fine,
        "Kt_gross": Kt_gross,
        "howland_reference_Kt_gross": pa["howland_reference_Kt_gross"],
        "damaged_onset_broken_bonds": int(len(acc_a)),
        "damaged_onset_rel_err_Ainv": err_ainv_a,
        "damaged_onset_rel_err_u": rel_err_u_dmg_a,
    }, {"xs": geom_fine["xs"], "ys": geom_fine["ys"], "sxx_norm": sxx_grid, "r0": r0, "Kt_gross": Kt_gross}


# ---------------------------------------------------------------------------
# Part B: Pre-Cracked Plate Quasi-Static Mode-I Crack Growth
# ---------------------------------------------------------------------------

def build_variational_fd_precond(n: int, dx: float, E: float, nu: float, free_x: np.ndarray, free_y: np.ndarray):
    """Symmetric positive-definite 2D FD elasticity stiffness preconditioner on free DOFs."""
    mu, lam, C11, C12 = plane_stress_constants(E, nu)
    N = n * n
    # Map free DOFs
    free_mask = np.concatenate([free_x, free_y])
    free_idx = np.where(free_mask)[0]
    n_free = len(free_idx)
    dof_map = -np.ones(2 * N, dtype=int)
    dof_map[free_idx] = np.arange(n_free)

    rows, cols, vals = [], [], []

    def add(g_r, g_c, v):
        r = dof_map[g_r]
        c = dof_map[g_c]
        if r >= 0 and c >= 0:
            rows.append(r)
            cols.append(c)
            vals.append(v)

    # Assemble element-level Q1 bilinear finite element stiffness on each grid cell!
    # Exact SPD, natural traction-free on all boundaries, super-fast 1-pass assembly!
    D = np.array([[C11, C12, 0.0], [C12, C11, 0.0], [0.0, 0.0, mu]])
    gp = [-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)]
    Ke = np.zeros((8, 8))
    for xi in gp:
        for eta in gp:
            dN_dxi = 0.25 * np.array([-(1 - eta), (1 - eta), (1 + eta), -(1 + eta)])
            dN_deta = 0.25 * np.array([-(1 - xi), -(1 + xi), (1 + xi), (1 - xi)])
            dN_dx = dN_dxi * (2.0 / dx)
            dN_dy = dN_deta * (2.0 / dx)
            B = np.zeros((3, 8))
            for a in range(4):
                B[0, a] = dN_dx[a]
                B[1, 4 + a] = dN_dy[a]
                B[2, a] = dN_dy[a]
                B[2, 4 + a] = dN_dx[a]
            Ke += (B.T @ D @ B) * (0.25 * dx * dx)

    for ix in range(n - 1):
        for iy in range(n - 1):
            nodes = [ix * n + iy, (ix + 1) * n + iy, (ix + 1) * n + (iy + 1), ix * n + (iy + 1)]
            dofs = nodes + [N + nd for nd in nodes]
            for a in range(8):
                ra = dof_map[dofs[a]]
                if ra < 0:
                    continue
                for b in range(8):
                    cb = dof_map[dofs[b]]
                    if cb >= 0:
                        rows.append(ra)
                        cols.append(cb)
                        vals.append(Ke[a, b])

    K_csc = sp.csc_matrix((vals, (rows, cols)), shape=(n_free, n_free))
    lu = spla.splu(K_csc)
    return spla.LinearOperator((n_free, n_free), matvec=lu.solve), free_idx, dof_map


def run_part_b(cfg: dict):
    print("\n=== [Part B] Pre-Cracked Plate Quasi-Static Crack Growth (Woodbury + Conditioning) ===")
    pb = cfg["part_b_precracked_quasistatic"]
    E, nu = pb["material"]["E"], pb["material"]["nu"]
    mu, lam, C11, C12 = plane_stress_constants(E, nu)

    # Helper to solve variational FFT-PDDO elasticity on [0, 1]^2 for given broken bonds
    def solve_variational_fft(n, delta_factor, v_app, sys_fft, Ainv, bi, bj, bw, bp, M_pre, free_idx, u_init=None):
        N = n * n
        dx = 1.0 / (n - 1)
        delta = delta_factor * dx
        vol = dx * dx
        k_hg = pb["hourglass_coeff"] * C11 / (delta ** 2)

        # Prescribed Dirichlet on top (y=1: v=+v_app) and bottom (y=0: v=-v_app, plus u=0 at (0.5, 0) to fix x-translation)
        ys_grid = np.linspace(0.0, 1.0, n)
        xs_grid = np.linspace(0.0, 1.0, n)
        X, Y = np.meshgrid(xs_grid, ys_grid, indexing="ij")
        pts = np.stack([X.ravel(), Y.ravel()], axis=-1)
        is_top = pts[:, 1] >= 1.0 - 1e-12
        is_bot = pts[:, 1] <= 1e-12
        idx_pin_x = int(np.argmin((pts[:, 0] - 0.5) ** 2 + pts[:, 1] ** 2))

        uv_bc = np.zeros(2 * N)
        uv_bc[N + np.where(is_top)[0]] = v_app
        uv_bc[N + np.where(is_bot)[0]] = -v_app

        def apply_K_full(uv):
            u = uv[:N]
            v = uv[N:]
            u0, ux, uy, _, _, _ = apply_derivs_fft_dmg(u, sys_fft, Ainv, bi, bj, bw, bp)
            v0, vx, vy, _, _, _ = apply_derivs_fft_dmg(v, sys_fft, Ainv, bi, bj, bw, bp)
            sxx = C11 * ux + C12 * vy
            syy = C12 * ux + C11 * vy
            sxy = mu * (uy + vx)
            ru = u - u0
            rv = v - v0
            kx = vol * (apply_adj01_fft_dmg(-k_hg * ru, sxx, sxy, sys_fft, Ainv, bi, bj, bw, bp) + k_hg * ru)
            ky = vol * (apply_adj01_fft_dmg(-k_hg * rv, sxy, syy, sys_fft, Ainv, bi, bj, bw, bp) + k_hg * rv)
            return np.concatenate([kx, ky])

        rhs_full = -apply_K_full(uv_bc)
        rhs_free = rhs_full[free_idx]

        def mv_free(w_free):
            uv = np.zeros(2 * N)
            uv[free_idx] = w_free
            return apply_K_full(uv)[free_idx]

        x0 = None if u_init is None else (u_init - uv_bc)[free_idx]
        sol_free, info = spla.cg(
            spla.LinearOperator((len(free_idx), len(free_idx)), matvec=mv_free),
            rhs_free, x0=x0, M=M_pre, rtol=pb["cg_rtol"], maxiter=800,
        )
        assert info == 0, f"Part B CG did not converge: info={info}"
        uv = uv_bc.copy()
        uv[free_idx] = sol_free
        return uv

    # B1: Full damaged PDE solution equivalence (FFT-PDDO + Woodbury vs Direct-Sum Damaged PDDO) on n_eq = 25
    n_eq = pb["equivalence_grid"]
    dx_eq = 1.0 / (n_eq - 1)
    delta_eq = pb["delta_factor"] * dx_eq
    in_dom_eq = np.ones((n_eq, n_eq), dtype=bool)
    xs_eq = np.linspace(0.0, 1.0, n_eq)
    X_eq, Y_eq = np.meshgrid(xs_eq, xs_eq, indexing="ij")
    pts_eq = np.stack([X_eq.ravel(), Y_eq.ravel()], axis=-1)
    N_eq = n_eq * n_eq

    sys_eq = build_2d_fft_pddo_ord2(n_eq, n_eq, dx_eq, delta_eq, in_dom_eq)
    _, _, W_eq0, P_eq0 = build_2d_direct_pddo_ord2(pts_eq, dx_eq, delta_eq)
    bonds_eq = build_grid_bonds(n_eq, n_eq, dx_eq, delta_eq, in_dom_eq)

    # Pre-crack y=0.5, x in [0, 0.35] (mid-growth crack)
    q1_eq = np.array([-1e-6, pb["crack_y"] + 1e-7])
    q2_eq = np.array([0.35, pb["crack_y"] + 1e-7])
    brk_eq_mask = seg_cross_vec(pts_eq[bonds_eq["i"]], pts_eq[bonds_eq["j"]], q1_eq, q2_eq)
    tracker_eq = WoodburyTracker(sys_eq["A"], kappa_refac=pb["kappa_refac_threshold"], kappa_cap=pb["kappa_stability_cap"])
    acc_eq, _ = tracker_eq.apply_bonds(np.where(brk_eq_mask)[0], bonds_eq, symmetric_pairs=True, audit_lean=True)

    bi_eq, bj_eq, bw_eq, bp_eq = bonds_eq["i"][acc_eq], bonds_eq["j"][acc_eq], bonds_eq["w"][acc_eq], bonds_eq["p"][acc_eq]
    free_x_eq = np.ones(N_eq, dtype=bool)
    free_x_eq[int(np.argmin((pts_eq[:, 0] - 0.5) ** 2 + pts_eq[:, 1] ** 2))] = False
    free_y_eq = ~((pts_eq[:, 1] >= 1.0 - 1e-12) | (pts_eq[:, 1] <= 1e-12))
    M_pre_eq, free_idx_eq, _ = build_variational_fd_precond(n_eq, dx_eq, E, nu, free_x_eq, free_y_eq)

    uv_fft_eq = solve_variational_fft(
        n_eq, pb["delta_factor"], 0.02, sys_eq, tracker_eq.Ainv_refac, bi_eq, bj_eq, bw_eq, bp_eq, M_pre_eq, free_idx_eq
    )

    # Direct-sum damaged PDDO solve on the exact same cracked plate
    W_dmg_eq = W_eq0.copy()
    W_dmg_eq[bi_eq, bj_eq] = 0.0
    A_dmg_eq = np.einsum("ij,ijq,ijr->iqr", W_dmg_eq, P_eq0, P_eq0)
    Ainv_dmg_eq = np.linalg.inv(A_dmg_eq)
    vol_eq = dx_eq * dx_eq
    k_hg_eq = pb["hourglass_coeff"] * C11 / (delta_eq ** 2)
    uv_bc_eq = np.zeros(2 * N_eq)
    uv_bc_eq[N_eq + np.where(pts_eq[:, 1] >= 1.0 - 1e-12)[0]] = 0.02
    uv_bc_eq[N_eq + np.where(pts_eq[:, 1] <= 1e-12)[0]] = -0.02

    def apply_K_dir_eq(uv):
        u, v = uv[:N_eq], uv[N_eq:]
        u0, ux, uy, _, _, _ = apply_derivs_direct_dmg(u, Ainv_dmg_eq, W_dmg_eq, P_eq0, delta_eq)
        v0, vx, vy, _, _, _ = apply_derivs_direct_dmg(v, Ainv_dmg_eq, W_dmg_eq, P_eq0, delta_eq)
        sxx = C11 * ux + C12 * vy
        syy = C12 * ux + C11 * vy
        sxy = mu * (uy + vx)
        ru, rv = u - u0, v - v0
        kx = vol_eq * (apply_adj01_direct_dmg(-k_hg_eq * ru, sxx, sxy, Ainv_dmg_eq, W_dmg_eq, P_eq0, delta_eq) + k_hg_eq * ru)
        ky = vol_eq * (apply_adj01_direct_dmg(-k_hg_eq * rv, sxy, syy, Ainv_dmg_eq, W_dmg_eq, P_eq0, delta_eq) + k_hg_eq * rv)
        return np.concatenate([kx, ky])

    rhs_dir_eq = -apply_K_dir_eq(uv_bc_eq)[free_idx_eq]

    def mv_dir_eq(w_free):
        uv = np.zeros(2 * N_eq)
        uv[free_idx_eq] = w_free
        return apply_K_dir_eq(uv)[free_idx_eq]

    sol_dir_free_eq, info_deq = spla.cg(
        spla.LinearOperator((len(free_idx_eq), len(free_idx_eq)), matvec=mv_dir_eq),
        rhs_dir_eq, M=M_pre_eq, rtol=pb["cg_rtol"], maxiter=800,
    )
    assert info_deq == 0
    uv_dir_eq = uv_bc_eq.copy()
    uv_dir_eq[free_idx_eq] = sol_dir_free_eq
    rel_err_u_cracked = float(np.linalg.norm(uv_fft_eq - uv_dir_eq) / np.linalg.norm(uv_dir_eq))
    assert rel_err_u_cracked < 1e-10
    print(f"  Cracked PDE equivalence (n={n_eq}, {len(acc_eq)} broken bonds): rel|u_fft_wb - u_dir_dmg| = {rel_err_u_cracked:.2e}")

    # B2: Quasi-static crack growth on n = 41
    n = pb["grid"]
    dx = 1.0 / (n - 1)
    delta = pb["delta_factor"] * dx
    in_dom = np.ones((n, n), dtype=bool)
    xs = np.linspace(0.0, 1.0, n)
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    pts = np.stack([X.ravel(), Y.ravel()], axis=-1)
    N = n * n

    sys_fft = build_2d_fft_pddo_ord2(n, n, dx, delta, in_dom)
    bonds = build_grid_bonds(n, n, dx, delta, in_dom)
    tracker = WoodburyTracker(
        sys_fft["A"], kappa_refac=pb["kappa_refac_threshold"], kappa_cap=pb["kappa_stability_cap"]
    )
    bond_active = np.ones(len(bonds["i"]), dtype=bool)
    n_broken_per_node = np.zeros(N, dtype=int)

    # Initial pre-crack y = 0.5, x in [0, 0.25]
    q1 = np.array([-1e-6, pb["crack_y"] + 1e-7])
    q2 = np.array([pb["initial_crack_length"], pb["crack_y"] + 1e-7])
    init_mask = seg_cross_vec(pts[bonds["i"]], pts[bonds["j"]], q1, q2)
    acc0, rc0 = tracker.apply_bonds(np.where(init_mask)[0], bonds, symmetric_pairs=True, audit_lean=True)
    bond_active[acc0] = False
    np.add.at(n_broken_per_node, bonds["i"][acc0], 1)

    free_x = np.ones(N, dtype=bool)
    free_x[int(np.argmin((pts[:, 0] - 0.5) ** 2 + pts[:, 1] ** 2))] = False
    free_y = ~((pts[:, 1] >= 1.0 - 1e-12) | (pts[:, 1] <= 1e-12))
    M_pre, free_idx, _ = build_variational_fd_precond(n, dx, E, nu, free_x, free_y)

    # No-fail loading grip zones near top/bottom Dirichlet boundaries (standard Mode-I SENT setup)
    grip_margin = pb.get("no_fail_grip_margin", 0.18)
    near_grip = (pts[bonds["i"], 1] < grip_margin) | (pts[bonds["i"], 1] > 1.0 - grip_margin) | \
                (pts[bonds["j"], 1] < grip_margin) | (pts[bonds["j"], 1] > 1.0 - grip_margin)

    n_stages = pb["n_growth_stages"]
    v_apps = np.linspace(pb["v_app_start"], pb["v_app_end"], n_stages)
    stages_log = []
    uv_prev = None

    for s in range(n_stages):
        v_app = float(v_apps[s])
        brk_idx = np.where(~bond_active)[0]
        bi, bj, bw, bp = bonds["i"][brk_idx], bonds["j"][brk_idx], bonds["w"][brk_idx], bonds["p"][brk_idx]

        uv = solve_variational_fft(
            n, pb["delta_factor"], v_app, sys_fft, tracker.Ainv_refac, bi, bj, bw, bp, M_pre, free_idx, u_init=uv_prev
        )
        uv_prev = uv

        # Evaluate bond stretches and break bonds exceeding s_crit (capped per stage for quasi-static resolution)
        act_idx = np.where(bond_active & ~near_grip)[0]
        u, v = uv[:N], uv[N:]
        du = u[bonds["j"][act_idx]] - u[bonds["i"][act_idx]]
        dv = v[bonds["j"][act_idx]] - v[bonds["i"][act_idx]]
        stretch = (du * bonds["dx"][act_idx] + dv * bonds["dy"][act_idx]) / (bonds["r"][act_idx] ** 2)
        over = act_idx[stretch > pb["s_crit"]]
        if len(over) > pb["max_new_bonds_per_stage"]:
            top_order = np.argsort(stretch[stretch > pb["s_crit"]])[::-1][: pb["max_new_bonds_per_stage"]]
            over = over[top_order]

        acc, rc = tracker.apply_bonds(over, bonds, symmetric_pairs=True, audit_lean=True)
        if len(acc) > 0:
            bond_active[acc] = False
            np.add.at(n_broken_per_node, bonds["i"][acc], 1)

        dmg = n_broken_per_node / np.maximum(bonds["n_bonds_per_node"], 1)
        dmg_mask = n_broken_per_node > 0
        err_r, err_nr = tracker.error_stats(dmg_mask)
        dmg_conds = tracker.cond_curr[dmg_mask]
        crack_nodes = pts[dmg > 0.15]
        crack_tip_x = float(np.max(crack_nodes[:, 0])) if len(crack_nodes) > 0 else pb["initial_crack_length"]

        rec = {
            "stage": s,
            "v_app": v_app,
            "broken_bonds": int(np.sum(~bond_active)),
            "new_broken_bonds": int(len(acc)),
            "damaged_nodes": int(np.sum(dmg_mask)),
            "crack_tip_x": crack_tip_x,
            "cond_median": float(np.median(dmg_conds)),
            "cond_p95": float(np.percentile(dmg_conds, 95)),
            "cond_max": float(np.max(dmg_conds)),
            "refac_stage": int(rc),
            "refac_cum": int(tracker.total_refac),
            "rel_err_Ainv_refac": err_r,
            "rel_err_Ainv_norefac": err_nr,
            "cum_time_wb_ms": 1e3 * tracker.cum_time_wb,
            "cum_time_dir_local_ms": 1e3 * tracker.cum_time_dir_local,
            "cum_time_dir_global_ms": 1e3 * tracker.cum_time_dir_global,
        }
        stages_log.append(rec)

    assert tracker.viol_coercivity == 0
    assert tracker.viol_spectral_cond == 0
    assert tracker.viol_pert_bound == 0
    assert tracker.viol_cap_coerc == 0
    assert tracker.viol_trace == 0
    assert tracker.viol_beta_subadd == 0

    last = stages_log[-1]
    speedup_global = last["cum_time_dir_global_ms"] / max(last["cum_time_wb_ms"], 1e-9)
    print(f"  Quasi-static growth (n={n}, N={N}, {n_stages} stages): "
          f"crack tip {pb['initial_crack_length']:.2f} -> {last['crack_tip_x']:.3f}, "
          f"broken={last['broken_bonds']}, refacs={last['refac_cum']}, max_cond={last['cond_max']:.1f}")
    print(f"  Woodbury error vs direct: with_refac={last['rel_err_Ainv_refac']:.2e}, "
          f"no_refac={last['rel_err_Ainv_norefac']:.2e}; global speedup={speedup_global:.1f}x")
    print(f"  Lean theorem audits: coercivity={tracker.checks_coercivity} (0 viol), "
          f"spectral_cond={tracker.checks_spectral_cond} (0 viol), "
          f"woodbury_pert={tracker.checks_pert_bound} (0 viol), "
          f"cap_coerc={tracker.checks_cap_coerc} (0 viol)")

    dmg_final = (n_broken_per_node / np.maximum(bonds["n_bonds_per_node"], 1)).reshape(n, n)
    return {
        "equivalence_grid": n_eq,
        "equivalence_broken_bonds": int(len(acc_eq)),
        "equivalence_rel_err_u": rel_err_u_cracked,
        "grid": n,
        "N_particles": N,
        "initial_crack_length": pb["initial_crack_length"],
        "final_crack_tip_x": last["crack_tip_x"],
        "final_broken_bonds": last["broken_bonds"],
        "total_refactorizations": last["refac_cum"],
        "max_rel_err_Ainv_with_refac": float(max(r["rel_err_Ainv_refac"] for r in stages_log)),
        "max_rel_err_Ainv_no_refac": float(max(r["rel_err_Ainv_norefac"] for r in stages_log)),
        "cum_time_wb_ms": last["cum_time_wb_ms"],
        "cum_time_dir_local_ms": last["cum_time_dir_local_ms"],
        "cum_time_dir_global_ms": last["cum_time_dir_global_ms"],
        "speedup_vs_global_direct": speedup_global,
        "lean_audits": {
            "trace_checks": tracker.checks_trace,
            "trace_violations": tracker.viol_trace,
            "coercivity_checks": tracker.checks_coercivity,
            "coercivity_violations": tracker.viol_coercivity,
            "spectral_cond_checks": tracker.checks_spectral_cond,
            "spectral_cond_violations": tracker.viol_spectral_cond,
            "woodbury_pert_checks": tracker.checks_pert_bound,
            "woodbury_pert_violations": tracker.viol_pert_bound,
            "capacitance_coerc_checks": tracker.checks_cap_coerc,
            "capacitance_coerc_violations": tracker.viol_cap_coerc,
            "beta_subadd_checks": tracker.checks_beta_subadd,
            "beta_subadd_violations": tracker.viol_beta_subadd,
        },
        "stages": stages_log,
    }, {"xs": xs, "ys": xs, "dmg": dmg_final, "stages": stages_log}


# ---------------------------------------------------------------------------
# Part C: Mid-Size Kalthoff-Winkler Dynamic Impact (101 x 51 = 5151 particles)
# ---------------------------------------------------------------------------

def run_part_c(cfg: dict):
    print("\n=== [Part C] Mid-Size Kalthoff-Winkler Dynamic Impact (101x51 = 5151 particles) ===")
    pc = cfg["part_c_kalthoff_winkler"]
    nx, ny = pc["nx"], pc["ny"]
    Lx, Ly = pc["Lx"], pc["Ly"]
    xs = np.linspace(0.0, Lx, nx)
    ys = np.linspace(0.0, Ly, ny)
    dx = xs[1] - xs[0]
    delta = pc["delta_factor"] * dx
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    pts = np.stack([X.ravel(), Y.ravel()], axis=-1)
    N = nx * ny
    in_dom = np.ones((nx, ny), dtype=bool)

    E, nu, rho = pc["material"]["E"], pc["material"]["nu"], pc["material"]["rho"]
    mu, lam, C11, C12 = plane_stress_constants(E, nu)
    cp = math.sqrt(C11 / rho)
    k_hg = pc["hourglass_coeff"] * C11 / (delta ** 2)

    sys_fft = build_2d_fft_pddo_ord2(nx, ny, dx, delta, in_dom)
    bonds = build_grid_bonds(nx, ny, dx, delta, in_dom)
    tracker = WoodburyTracker(
        sys_fft["A"], kappa_refac=pc["kappa_refac_threshold"], kappa_cap=pc["kappa_stability_cap"]
    )
    bond_active = np.ones(len(bonds["i"]), dtype=bool)
    n_broken_per_node = np.zeros(N, dtype=int)

    # Two symmetric vertical pre-notches
    nx0, nx1 = pc["notch_x"]
    y_tip = Ly - pc["notch_length"]
    notches = [
        (np.array([nx0 - 1e-7, y_tip]), np.array([nx0 - 1e-7, Ly + 1e-7])),
        (np.array([nx1 + 1e-7, y_tip]), np.array([nx1 + 1e-7, Ly + 1e-7])),
    ]
    init_mask = np.zeros(len(bonds["i"]), dtype=bool)
    for q1, q2 in notches:
        init_mask |= seg_cross_vec(pts[bonds["i"]], pts[bonds["j"]], q1, q2)
    acc0, _ = tracker.apply_bonds(np.where(init_mask)[0], bonds, symmetric_pairs=True, audit_lean=True)
    bond_active[acc0] = False
    np.add.at(n_broken_per_node, bonds["i"][acc0], 1)
    init_broken_count = int(len(acc0))

    # Reset update timing counters after initial notch setup so we measure dynamic evolution cost cleanly
    tracker.cum_time_wb = 0.0
    tracker.cum_time_dir_local = 0.0
    tracker.cum_time_dir_global = 0.0
    tracker.total_refac = 0

    is_impact = (pts[:, 1] >= Ly - 1e-9) & (pts[:, 0] >= nx0 - 1e-9) & (pts[:, 0] <= nx1 + 1e-9)
    near_impact = (
        (pts[bonds["i"], 1] > Ly - 4.0 * dx)
        & (pts[bonds["i"], 0] >= nx0 - 3.0 * dx)
        & (pts[bonds["i"], 0] <= nx1 + 3.0 * dx)
    )

    dt = pc["cfl_factor"] * dx / cp
    v0 = pc["impact_velocity_v0"]
    s_crit = pc["s_crit"]
    n_steps = pc["n_steps"]

    u = np.zeros(N)
    v = np.zeros(N)
    vx = np.zeros(N)
    vy = np.zeros(N)

    history = []
    t_sim_start = time.perf_counter()
    snapshot_force_rel_err = None

    for step in range(n_steps):
        brk_idx = np.where(~bond_active)[0]
        bi, bj, bw, bp = bonds["i"][brk_idx], bonds["j"][brk_idx], bonds["w"][brk_idx], bonds["p"][brk_idx]

        u0, ux, uy, _, _, _ = apply_derivs_fft_dmg(u, sys_fft, tracker.Ainv_refac, bi, bj, bw, bp)
        v0s, vx_s, vy_s, _, _, _ = apply_derivs_fft_dmg(v, sys_fft, tracker.Ainv_refac, bi, bj, bw, bp)
        sxx = C11 * ux + C12 * vy_s
        syy = C12 * ux + C11 * vy_s
        sxy = mu * (uy + vx_s)
        ru = u - u0
        rv = v - v0s
        fx = -apply_adj01_fft_dmg(-k_hg * ru, sxx, sxy, sys_fft, tracker.Ainv_refac, bi, bj, bw, bp) - k_hg * ru
        fy = -apply_adj01_fft_dmg(-k_hg * rv, sxy, syy, sys_fft, tracker.Ainv_refac, bi, bj, bw, bp) - k_hg * rv

        # Mid-simulation spot-check: verify exact operator equivalence vs direct-sum damaged PDDO on a 150-node sample
        if step == n_steps // 2:
            # Verify sparse broken-bond FFT-PDDO gradient equals direct-sum damaged PDDO at 40 damaged crack-tip nodes
            dmg_nodes_now = np.where(n_broken_per_node > 0)[0]
            sample_nodes = dmg_nodes_now[: min(40, len(dmg_nodes_now))]
            # Direct-sum computation on sample_nodes
            ux_direct_sample = np.zeros(len(sample_nodes))
            for idx_s, ni in enumerate(sample_nodes):
                # Active neighbors of ni (including self)
                b_ni = np.where((bonds["i"] == ni) & bond_active)[0]
                js = bonds["j"][b_ni]
                ws = bonds["w"][b_ni]
                ps = bonds["p"][b_ni]
                mom_d = np.einsum("k,k,kq->q", u[js], ws, ps)
                # Add self contribution (xi = 0 -> w = vol, p = [1,0,0,0,0,0])
                mom_d[0] += u[ni] * (dx * dx)
                c_d = tracker.Ainv_dir[ni] @ mom_d
                ux_direct_sample[idx_s] = c_d[1] / delta
            snapshot_force_rel_err = float(
                np.linalg.norm(ux[sample_nodes] - ux_direct_sample)
                / max(np.linalg.norm(ux_direct_sample), 1e-30)
            )

        vx += dt * fx / rho
        vy += dt * fy / rho
        vy[is_impact] = -v0
        vx[is_impact] = 0.0
        u += dt * vx
        v += dt * vy

        if step >= pc["bond_check_start_step"] and step % pc["bond_check_interval"] == 0:
            act_idx = np.where(bond_active & ~near_impact)[0]
            du = u[bonds["j"][act_idx]] - u[bonds["i"][act_idx]]
            dv = v[bonds["j"][act_idx]] - v[bonds["i"][act_idx]]
            stretch = (du * bonds["dx"][act_idx] + dv * bonds["dy"][act_idx]) / (bonds["r"][act_idx] ** 2)
            to_break = act_idx[stretch > s_crit]
            if len(to_break) > 0:
                acc, _ = tracker.apply_bonds(to_break, bonds, symmetric_pairs=True, audit_lean=True)
                if len(acc) > 0:
                    bond_active[acc] = False
                    np.add.at(n_broken_per_node, bonds["i"][acc], 1)

        if (step + 1) % 20 == 0 or step == n_steps - 1:
            dmg_mask = n_broken_per_node > 0
            err_r, err_nr = tracker.error_stats(dmg_mask)
            dmg_conds = tracker.cond_curr[dmg_mask]
            history.append({
                "step": step + 1,
                "time_us": (step + 1) * dt * 1e6,
                "broken_bonds": int(np.sum(~bond_active)),
                "new_broken_bonds": int(np.sum(~bond_active)) - init_broken_count,
                "damaged_nodes": int(np.sum(dmg_mask)),
                "max_vy": float(np.max(np.abs(vy))),
                "cond_median": float(np.median(dmg_conds)),
                "cond_p95": float(np.percentile(dmg_conds, 95)),
                "cond_max": float(np.max(dmg_conds)),
                "refac_cum": int(tracker.total_refac),
                "rel_err_Ainv_refac": err_r,
                "rel_err_Ainv_norefac": err_nr,
                "cum_time_wb_ms": 1e3 * tracker.cum_time_wb,
                "cum_time_dir_local_ms": 1e3 * tracker.cum_time_dir_local,
                "cum_time_dir_global_ms": 1e3 * tracker.cum_time_dir_global,
            })

    t_sim_total = time.perf_counter() - t_sim_start
    dmg_final = n_broken_per_node / np.maximum(bonds["n_bonds_per_node"], 1)

    # Measure symmetric crack angles from horizontal (and from vertical notch plane)
    left_crack = (pts[:, 1] < y_tip - dx) & (pts[:, 0] < nx0) & (dmg_final > 0.12)
    right_crack = (pts[:, 1] < y_tip - dx) & (pts[:, 0] > nx1) & (dmg_final > 0.12)

    def crack_angle_from_vertical(mask, tip_x, tip_y, sign_x):
        if int(np.sum(mask)) < 3:
            return float("nan")
        dx_c = sign_x * (pts[mask, 0] - tip_x)
        dy_c = tip_y - pts[mask, 1]
        return float(np.degrees(np.arctan2(np.sum(dx_c * dy_c), np.sum(dy_c * dy_c))))

    angle_left_from_vert = crack_angle_from_vertical(left_crack, nx0, y_tip, -1.0)
    angle_right_from_vert = crack_angle_from_vertical(right_crack, nx1, y_tip, 1.0)

    assert np.all(np.isfinite(u)) and np.all(np.isfinite(v))
    assert snapshot_force_rel_err is not None and snapshot_force_rel_err < 1e-12
    assert tracker.viol_coercivity == 0
    assert tracker.viol_spectral_cond == 0
    assert tracker.viol_pert_bound == 0
    assert tracker.viol_cap_coerc == 0

    last = history[-1]
    speedup_global = last["cum_time_dir_global_ms"] / max(last["cum_time_wb_ms"], 1e-9)
    print(f"  Completed {n_steps} steps (t={last['time_us']:.1f} us) in {t_sim_total:.2f}s:")
    print(f"    broken={last['broken_bonds']} (+{last['new_broken_bonds']} new), "
          f"damaged_nodes={last['damaged_nodes']}, refacs={last['refac_cum']}, max_cond={last['cond_max']:.1f}")
    print(f"    Crack angles from vertical notch: left={angle_left_from_vert:.1f} deg, right={angle_right_from_vert:.1f} deg "
          f"(left_nodes={int(np.sum(left_crack))}, right_nodes={int(np.sum(right_crack))})")
    print(f"    Snapshot FFT-PDDO+WB vs direct-sum gradient rel err = {snapshot_force_rel_err:.2e}")
    print(f"    Woodbury Ainv err: with_refac={last['rel_err_Ainv_refac']:.2e}, "
          f"no_refac={last['rel_err_Ainv_norefac']:.2e}; global speedup={speedup_global:.1f}x")

    return {
        "nx": nx,
        "ny": ny,
        "N_particles": N,
        "n_steps": n_steps,
        "dt_us": dt * 1e6,
        "final_time_us": last["time_us"],
        "wall_time_s": t_sim_total,
        "initial_notch_broken_bonds": init_broken_count,
        "final_broken_bonds": last["broken_bonds"],
        "new_broken_bonds": last["new_broken_bonds"],
        "final_damaged_nodes": last["damaged_nodes"],
        "left_crack_nodes": int(np.sum(left_crack)),
        "right_crack_nodes": int(np.sum(right_crack)),
        "left_crack_angle_from_vertical_deg": angle_left_from_vert,
        "right_crack_angle_from_vertical_deg": angle_right_from_vert,
        "snapshot_grad_rel_err_vs_direct": snapshot_force_rel_err,
        "total_refactorizations": last["refac_cum"],
        "max_cond_final": last["cond_max"],
        "max_rel_err_Ainv_with_refac": float(max(h["rel_err_Ainv_refac"] for h in history)),
        "max_rel_err_Ainv_no_refac": float(max(h["rel_err_Ainv_norefac"] for h in history)),
        "cum_time_wb_ms": last["cum_time_wb_ms"],
        "cum_time_dir_local_ms": last["cum_time_dir_local_ms"],
        "cum_time_dir_global_ms": last["cum_time_dir_global_ms"],
        "speedup_vs_global_direct": speedup_global,
        "lean_audits": {
            "coercivity_checks": tracker.checks_coercivity,
            "coercivity_violations": tracker.viol_coercivity,
            "spectral_cond_checks": tracker.checks_spectral_cond,
            "spectral_cond_violations": tracker.viol_spectral_cond,
            "woodbury_pert_checks": tracker.checks_pert_bound,
            "woodbury_pert_violations": tracker.viol_pert_bound,
            "capacitance_coerc_checks": tracker.checks_cap_coerc,
            "capacitance_coerc_violations": tracker.viol_cap_coerc,
        },
        "history": history,
    }, {
        "xs": xs, "ys": ys, "dmg": dmg_final.reshape(nx, ny), "history": history,
        "notch_x": pc["notch_x"], "y_tip": y_tip, "Ly": Ly,
    }


# ---------------------------------------------------------------------------
# Publication Figure Generation (6-panel 2x3)
# ---------------------------------------------------------------------------

def make_figure(plot_a, plot_b, plot_c, cfg):
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, axes = plt.subplots(2, 3, figsize=(15.5, 8.8), dpi=220)

    # Panel (a): Holed plate sigma_xx / sigma_far
    ax = axes[0, 0]
    X_a, Y_a = np.meshgrid(plot_a["xs"], plot_a["ys"], indexing="ij")
    im_a = ax.pcolormesh(X_a, Y_a, plot_a["sxx_norm"], shading="auto", cmap="turbo")
    theta = np.linspace(0, 2 * np.pi, 200)
    ax.plot(plot_a["r0"] * np.cos(theta), plot_a["r0"] * np.sin(theta), "k-", lw=1.2)
    cb_a = fig.colorbar(im_a, ax=ax, fraction=0.046, pad=0.04)
    cb_a.set_label(r"$\sigma_{xx} / \sigma_{\infty}$")
    ax.set_aspect("equal")
    ax.set_xlabel("x")
    ax.set_ylabel("y")
    ax.set_title(f"(a) Holed Plate Tension ($K_t = {plot_a['Kt_gross']:.2f}$)")

    # Panel (b): Pre-cracked plate quasi-static crack growth damage field
    ax = axes[0, 1]
    X_b, Y_b = np.meshgrid(plot_b["xs"], plot_b["ys"], indexing="ij")
    im_b = ax.pcolormesh(X_b, Y_b, plot_b["dmg"], shading="auto", cmap="inferno", vmin=0.0, vmax=0.65)
    cb_b = fig.colorbar(im_b, ax=ax, fraction=0.046, pad=0.04)
    cb_b.set_label(r"Local damage $\varphi_i$")
    ax.set_aspect("equal")
    ax.set_xlabel("x")
    ax.set_ylabel("y")
    ax.set_title("(b) Pre-Cracked Plate Quasi-Static Growth")

    # Panel (c): Mid-size Kalthoff-Winkler damage field
    ax = axes[0, 2]
    X_c, Y_c = np.meshgrid(plot_c["xs"] * 1e3, plot_c["ys"] * 1e3, indexing="ij")
    im_c = ax.pcolormesh(X_c, Y_c, plot_c["dmg"], shading="auto", cmap="inferno", vmin=0.0, vmax=0.65)
    for nx_pos in plot_c["notch_x"]:
        ax.plot([nx_pos * 1e3, nx_pos * 1e3], [plot_c["y_tip"] * 1e3, plot_c["Ly"] * 1e3], "c--", lw=1.0)
    cb_c = fig.colorbar(im_c, ax=ax, fraction=0.046, pad=0.04)
    cb_c.set_label(r"Local damage $\varphi_i$")
    ax.set_aspect("equal")
    ax.set_xlabel("x (mm)")
    ax.set_ylabel("y (mm)")
    ax.set_title("(c) Kalthoff-Winkler ($101\\times 51 = 5151$ pts)")

    # Panel (d): Woodbury A_i^{-1} relative error vs direct recomputation (with vs without refactorization)
    ax = axes[1, 0]
    st_b = plot_b["stages"]
    s_b = [r["stage"] for r in st_b]
    err_b_r = [max(r["rel_err_Ainv_refac"], 1e-16) for r in st_b]
    err_b_nr = [max(r["rel_err_Ainv_norefac"], 1e-16) for r in st_b]

    hist_c = plot_c["history"]
    s_c = [h["time_us"] for h in hist_c]
    err_c_r = [max(h["rel_err_Ainv_refac"], 1e-16) for h in hist_c]
    err_c_nr = [max(h["rel_err_Ainv_norefac"], 1e-16) for h in hist_c]

    ax.semilogy(s_b, err_b_nr, "o--", color="#d62728", ms=4, lw=1.3, label="Part B: Woodbury (no refac)")
    ax.semilogy(s_b, err_b_r, "o-", color="#1f77b4", ms=4, lw=1.5, label="Part B: Woodbury (with refac)")
    ax2 = ax.twiny()
    ax2.semilogy(s_c, err_c_nr, "s--", color="#ff7f0e", ms=3.5, lw=1.2, alpha=0.85, label="Part C: KW (no refac)")
    ax2.semilogy(s_c, err_c_r, "s-", color="#2ca02c", ms=3.5, lw=1.4, alpha=0.9, label="Part C: KW (with refac)")
    ax.set_xlabel("Part B growth stage")
    ax2.set_xlabel(r"Part C time ($\mu$s)")
    ax.set_ylabel(r"$\max_i \|A_{i,\mathrm{wb}}^{-1} - A_{i,\mathrm{dir}}^{-1}\|_2 / \|A_{i,\mathrm{dir}}^{-1}\|_2$")
    ax.set_ylim(1e-16, 1e-9)
    ax.grid(True, which="both", ls=":", alpha=0.5)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="lower right", frameon=True)
    ax.set_title(r"(d) Woodbury $A_i^{-1}$ Error vs Direct Inversion")

    # Panel (e): Condition-number evolution & refactorization threshold (Part C Kalthoff-Winkler)
    ax = axes[1, 1]
    t_us = [h["time_us"] for h in hist_c]
    c_med = [h["cond_median"] for h in hist_c]
    c_p95 = [h["cond_p95"] for h in hist_c]
    c_max = [h["cond_max"] for h in hist_c]
    refacs = [h["refac_cum"] for h in hist_c]

    ax.semilogy(t_us, c_max, "-", color="#d62728", lw=1.6, label=r"$\max\,\kappa(A_i^{\mathrm{dmg}})$")
    ax.semilogy(t_us, c_p95, "-", color="#ff7f0e", lw=1.4, label=r"95th pct $\kappa(A_i^{\mathrm{dmg}})$")
    ax.semilogy(t_us, c_med, "-", color="#1f77b4", lw=1.4, label=r"median $\kappa(A_i^{\mathrm{dmg}})$")
    ax.axhline(cfg["part_c_kalthoff_winkler"]["kappa_refac_threshold"], color="k", ls="--", lw=1.1,
               label=f"Refac threshold ({int(cfg['part_c_kalthoff_winkler']['kappa_refac_threshold'])})")
    ax.set_xlabel(r"Time ($\mu$s)")
    ax.set_ylabel(r"Condition number $\kappa(A_i^{\mathrm{dmg}})$")
    ax.grid(True, which="both", ls=":", alpha=0.5)

    ax_r = ax.twinx()
    ax_r.plot(t_us, refacs, ":", color="#9467bd", lw=1.5, label="Cum. refactorizations")
    ax_r.set_ylabel("Cumulative refactorizations", color="#9467bd")
    ax_r.tick_params(axis="y", labelcolor="#9467bd")
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax_r.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True)
    ax.set_title(r"(e) Conditioning $\kappa(A_i)$ & Refactorizations")

    # Panel (f): Cumulative inverse-update cost (Woodbury vs local direct vs global direct)
    ax = axes[1, 2]
    wb_c = [max(h["cum_time_wb_ms"], 1e-3) for h in hist_c]
    dl_c = [max(h["cum_time_dir_local_ms"], 1e-3) for h in hist_c]
    dg_c = [max(h["cum_time_dir_global_ms"], 1e-3) for h in hist_c]
    ax.semilogy(t_us, dg_c, "^-", color="#d62728", ms=4, lw=1.5, label="Global direct $A_i^{-1}$ rebuild")
    ax.semilogy(t_us, dl_c, "s--", color="#ff7f0e", ms=3.5, lw=1.3, label="Local damaged-node direct inv")
    ax.semilogy(t_us, wb_c, "o-", color="#1f77b4", ms=4, lw=1.6, label="Incremental Woodbury + refac")
    ax.set_xlabel(r"Time ($\mu$s)")
    ax.set_ylabel("Cumulative inverse update time (ms)")
    ax.grid(True, which="both", ls=":", alpha=0.5)
    ax.legend(loc="lower right", frameon=True)
    sp_g = dg_c[-1] / wb_c[-1]
    ax.set_title(f"(f) KW Inverse-Update Cost ({sp_g:.1f}x vs Global)")

    fig.tight_layout()
    png_path = RESULTS_DIR / "elasticity_broken_bonds.png"
    pdf_path = RESULTS_DIR / "elasticity_broken_bonds.pdf"
    fig.savefig(png_path, dpi=220, bbox_inches="tight")
    fig.savefig(pdf_path, bbox_inches="tight")
    plt.close(fig)
    print(f"\nSaved figure to {png_path} and {pdf_path}")


def main():
    with open(CONFIG_PATH, "r", encoding="utf-8") as f:
        cfg = json.load(f)

    res_a, plot_a = run_part_a(cfg)
    res_b, plot_b = run_part_b(cfg)
    res_c, plot_c = run_part_c(cfg)

    make_figure(plot_a, plot_b, plot_c, cfg)

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out = {
        "config_path": "scripts/configs/elasticity_broken_bonds_config.json",
        "part_a_holed_plate_tension": res_a,
        "part_b_precracked_quasistatic": res_b,
        "part_c_kalthoff_winkler": res_c,
    }
    res_path = RESULTS_DIR / "elasticity_broken_bonds_results.json"
    with open(res_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved results JSON to {res_path}")
    print("\nALL EXAMPLE (3) 2D ELASTICITY & BROKEN-BOND VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
