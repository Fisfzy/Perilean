#!/usr/bin/env python3
"""End-to-End Crack Propagation Cost Benchmark for FFT-PDDO.

Measures full end-to-end wall-clock runtime, per-phase breakdown, operator memory,
and machine-precision trajectory equivalence for 2D Kalthoff-Winkler dynamic crack
propagation across four schemes:
  1. fft_woodbury     : chi-masked 2D FFT-PDDO + incremental Woodbury A_i^{-1} update
                        (with condition-number refactorization)
  2. fft_local_inv    : chi-masked 2D FFT-PDDO + local direct np.linalg.inv on damaged
                        particles only
  3. fft_global_inv   : chi-masked 2D FFT-PDDO + global np.linalg.inv on all N particles
                        per bond-breaking event (PR #9 reference)
  4. direct_csr_local : vectorized SciPy CSR direct-sum PDDO (D0, Dx, Dy with zero-copy
                        CSC adjoints D0.T, Dx.T, Dy.T) + local A_i^{-1} & in-place CSR
                        row update on damaged particles

Structure:
  Part A — Exact PR #9 Kalthoff-Winkler baseline (101x51, delta/dx=3.01, 480 steps),
           single-threaded fair comparison (workers=1 vs single-threaded SciPy CSR)
           plus multi-threaded FFT reference (workers=-1).
  Part B — Horizon-ratio sweep (delta/dx in {3.01, 4.01, 5.01, 6.01, 8.01, 10.01}) on
           full Kalthoff-Winkler runs (101x51, 240 steps) to identify the exact 2D
           end-to-end crossover between FFT-PDDO and Direct CSR PDDO.
  Part C — Grid-size scaling sweep (51x26 to 201x101, N=1,326..20,301) at delta/dx=3.01
           and delta/dx=8.01 (160 steps).
  Part D — Shape-matrix update micro-benchmark (rank-k Woodbury / Sherman-Morrison vs
           direct np.linalg.inv across basis sizes m in {6, 10, 15, 20}).
"""

import json
import math
import platform
import time
from datetime import datetime, timezone
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import psutil
import scipy
import scipy.sparse as sp
from scipy.fft import irfft2, next_fast_len, rfft2


SCRIPT_DIR = Path(__file__).resolve().parent
CONFIG_PATH = SCRIPT_DIR / "configs" / "crack_propagation_e2e_config.json"
RESULTS_DIR = SCRIPT_DIR / "results"

EXPS_2D_ORD2 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def collect_hardware_info() -> dict:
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
        "csr_threading": "single-threaded SciPy csr_matrix / csc_matrix matvec",
    }


def plane_stress_constants(E: float, nu: float):
    mu = E / (2.0 * (1.0 + nu))
    lam = E * nu / (1.0 - nu ** 2)
    C11 = lam + 2.0 * mu
    C12 = lam
    return mu, lam, C11, C12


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


def build_grid_bonds(nx: int, ny: int, dx: float, delta: float):
    """Build directed non-self bond table (i -> j, i != j) within horizon delta on rectangular grid."""
    vol = dx * dx
    M_half = int(math.floor(delta / dx + 1e-12))
    N = nx * ny
    idx_map = np.arange(N, dtype=np.int32).reshape(nx, ny)

    all_i, all_j, all_w, all_p, all_r, all_dx, all_dy = [], [], [], [], [], [], []
    m_nbr_inc_self = 1
    for dix in range(-M_half, M_half + 1):
        for diy in range(-M_half, M_half + 1):
            if dix == 0 and diy == 0:
                continue
            r2 = (dix * dx) ** 2 + (diy * dx) ** 2
            if r2 <= delta ** 2 + 1e-12:
                m_nbr_inc_self += 1
                w = math.exp(-4.0 * r2 / (delta ** 2)) * vol
                sx = dix * dx / delta
                sy = diy * dx / delta
                p = np.array([1.0, sx, sy, sx * sx, sx * sy, sy * sy], dtype=np.float64)
                x0, x1 = max(0, -dix), min(nx, nx - dix)
                y0, y1 = max(0, -diy), min(ny, ny - diy)
                ii = idx_map[x0:x1, y0:y1].ravel()
                jj = idx_map[x0 + dix:x1 + dix, y0 + diy:y1 + diy].ravel()
                m_b = len(ii)
                if m_b == 0:
                    continue
                all_i.append(ii)
                all_j.append(jj)
                all_w.append(np.full(m_b, w, dtype=np.float64))
                all_p.append(np.broadcast_to(p, (m_b, 6)).copy())
                all_r.append(np.full(m_b, math.sqrt(r2), dtype=np.float64))
                all_dx.append(np.full(m_b, dix * dx, dtype=np.float64))
                all_dy.append(np.full(m_b, diy * dx, dtype=np.float64))

    bond_i = np.concatenate(all_i)
    bond_j = np.concatenate(all_j)
    bond_w = np.concatenate(all_w)
    bond_p = np.vstack(all_p)
    bond_r = np.concatenate(all_r)
    bond_dx = np.concatenate(all_dx)
    bond_dy = np.concatenate(all_dy)

    key_fwd = bond_i.astype(np.int64) * N + bond_j.astype(np.int64)
    order = np.argsort(key_fwd)
    sorted_keys = key_fwd[order]
    key_rev = bond_j.astype(np.int64) * N + bond_i.astype(np.int64)
    pos = np.searchsorted(sorted_keys, key_rev)
    bond_rev = order[pos]

    mem_bytes = (
        bond_i.nbytes + bond_j.nbytes + bond_w.nbytes + bond_p.nbytes
        + bond_r.nbytes + bond_dx.nbytes + bond_dy.nbytes + bond_rev.nbytes
    )
    return {
        "i": bond_i,
        "j": bond_j,
        "w": bond_w,
        "p": bond_p,
        "r": bond_r,
        "dx": bond_dx,
        "dy": bond_dy,
        "rev": bond_rev,
        "n_bonds_per_node": np.bincount(bond_i, minlength=N),
        "m_nbr": m_nbr_inc_self,
        "mem_mb": mem_bytes / (1024 ** 2),
    }


# ---------------------------------------------------------------------------
# FFT-PDDO Operator (clean, preallocated buffers, configurable workers)
# ---------------------------------------------------------------------------

class FftPddoOperator:
    """2D order-2 chi-masked FFT-PDDO with sparse broken-bond subtraction."""

    def __init__(self, nx: int, ny: int, dx: float, delta: float, workers: int = 1):
        self.nx = nx
        self.ny = ny
        self.N = nx * ny
        self.dx = dx
        self.delta = delta
        self.vol = dx * dx
        self.workers = workers

        M_half = int(math.floor(delta / dx + 1e-12))
        self.Nx_pad = next_fast_len(nx + 2 * M_half)
        self.Ny_pad = next_fast_len(ny + 2 * M_half)

        chi_pad = np.zeros((self.Nx_pad, self.Ny_pad), dtype=np.float64)
        chi_pad[:nx, :ny] = 1.0
        chi_hat = rfft2(chi_pad, workers=workers)

        ox = np.arange(self.Nx_pad)
        oy = np.arange(self.Ny_pad)
        sx_idx = np.where(ox <= self.Nx_pad // 2, ox, ox - self.Nx_pad) * dx
        sy_idx = np.where(oy <= self.Ny_pad // 2, oy, oy - self.Ny_pad) * dx
        KX, KY = np.meshgrid(sx_idx, sy_idx, indexing="ij")
        KR2 = KX * KX + KY * KY
        w_k = np.where(KR2 <= delta * delta + 1e-12, np.exp(-4.0 * KR2 / (delta * delta)) * self.vol, 0.0)
        ksx = KX / delta
        ksy = KY / delta

        unique_pairs = sorted({(a1 + a2, b1 + b2) for (a1, b1) in EXPS_2D_ORD2 for (a2, b2) in EXPS_2D_ORD2})
        assert len(unique_pairs) == 15

        K_hat = {}
        A_comp = {}
        for pa, pb in unique_pairs:
            Kh = rfft2((ksx ** pa) * (ksy ** pb) * w_k, workers=workers)
            K_hat[(pa, pb)] = Kh
            A_comp[(pa, pb)] = irfft2(np.conj(Kh) * chi_hat, s=(self.Nx_pad, self.Ny_pad), workers=workers)[:nx, :ny]

        A_grid = np.empty((nx, ny, 6, 6), dtype=np.float64)
        for q, (a1, b1) in enumerate(EXPS_2D_ORD2):
            for r, (a2, b2) in enumerate(EXPS_2D_ORD2):
                A_grid[:, :, q, r] = A_comp[(a1 + a2, b1 + b2)]

        self.A = A_grid.reshape(self.N, 6, 6).copy()
        self.Ainv = np.linalg.inv(self.A)
        self.K_mom_conj = [np.conj(K_hat[e]) for e in EXPS_2D_ORD2]
        self.K_mom_fwd = [K_hat[e] for e in EXPS_2D_ORD2]

        # Preallocated work buffers
        self._fp = np.zeros((self.Nx_pad, self.Ny_pad), dtype=np.float64)
        self._zp = np.zeros((self.Nx_pad, self.Ny_pad), dtype=np.float64)
        self._acc_hat = np.zeros((self.Nx_pad, self.Ny_pad // 2 + 1), dtype=np.complex128)
        self._mom = np.empty((self.N, 6), dtype=np.float64)

        # Dynamic broken-bond lists (bwp pre-multiplies bw * bp for fast bincount subtraction)
        self.bi = np.empty(0, dtype=np.int32)
        self.bj = np.empty(0, dtype=np.int32)
        self.bwp = np.empty((0, 6), dtype=np.float64)

    def set_broken_bonds(self, bi, bj, bw, bp):
        self.bi = bi
        self.bj = bj
        self.bwp = (bw[:, None] * bp) if len(bi) > 0 else np.empty((0, 6), dtype=np.float64)

    def operator_mem_mb(self) -> float:
        total = (
            self.A.nbytes
            + self.Ainv.nbytes
            + sum(k.nbytes for k in self.K_mom_conj)
            + sum(k.nbytes for k in self.K_mom_fwd)
            + self._fp.nbytes
            + self._zp.nbytes
            + self._acc_hat.nbytes
            + self._mom.nbytes
            + self.bi.nbytes
            + self.bj.nbytes
            + self.bwp.nbytes
        )
        return total / (1024 ** 2)

    def apply_derivs01(self, f: np.ndarray):
        """Compute [D_0 f, D_x f, D_y f] via FFT-PDDO + sparse broken-bond subtraction."""
        nx, ny = self.nx, self.ny
        Nx_pad, Ny_pad = self.Nx_pad, self.Ny_pad
        fp = self._fp
        fp.fill(0.0)
        fp[:nx, :ny] = f.reshape(nx, ny)
        fh = rfft2(fp, workers=self.workers)

        mom = self._mom
        for q in range(6):
            mom[:, q] = irfft2(
                self.K_mom_conj[q] * fh, s=(Nx_pad, Ny_pad), workers=self.workers
            )[:nx, :ny].ravel()
        if len(self.bi) > 0:
            neg_fj = -f[self.bj]
            for q in range(6):
                mom[:, q] += np.bincount(self.bi, weights=neg_fj * self.bwp[:, q], minlength=self.N)

        # Only need first 3 rows of Ainv for D_0, D_x, D_y
        c012 = np.einsum("iqr,ir->iq", self.Ainv[:, :3, :], mom)
        inv_d = 1.0 / self.delta
        return c012[:, 0], c012[:, 1] * inv_d, c012[:, 2] * inv_d

    def apply_adj01(self, h0: np.ndarray, hx: np.ndarray, hy: np.ndarray):
        """Exact discrete adjoint D_0^T h0 + D_x^T hx + D_y^T hy."""
        nx, ny = self.nx, self.ny
        Nx_pad, Ny_pad = self.Nx_pad, self.Ny_pad
        inv_d = 1.0 / self.delta
        Ainv = self.Ainv
        z = (
            Ainv[:, :, 0] * h0[:, None]
            + (Ainv[:, :, 1] * hx[:, None] + Ainv[:, :, 2] * hy[:, None]) * inv_d
        )
        acc_hat = self._acc_hat
        acc_hat.fill(0.0)
        zp = self._zp
        for q in range(6):
            zp.fill(0.0)
            zp[:nx, :ny] = z[:, q].reshape(nx, ny)
            acc_hat += self.K_mom_fwd[q] * rfft2(zp, workers=self.workers)
        out = irfft2(acc_hat, s=(Nx_pad, Ny_pad), workers=self.workers)[:nx, :ny].ravel()
        if len(self.bi) > 0:
            vals = -np.einsum("kq,kq->k", self.bwp, z[self.bi])
            out += np.bincount(self.bj, weights=vals, minlength=self.N)
        return out


# ---------------------------------------------------------------------------
# Direct CSR PDDO Operator (optimal fair baseline: 3 CSR + zero-copy CSC .T)
# ---------------------------------------------------------------------------

class DirectCsrPddoOperator:
    """Vectorized SciPy CSR direct-sum PDDO with in-place local row updates."""

    def __init__(self, nx: int, ny: int, dx: float, delta: float, pts: np.ndarray):
        self.nx = nx
        self.ny = ny
        self.N = nx * ny
        self.dx = dx
        self.delta = delta
        self.vol = dx * dx
        self.pts = pts

        M_half = int(math.floor(delta / dx + 1e-12))
        idx_map = np.arange(self.N, dtype=np.int32).reshape(nx, ny)

        rows_l, cols_l, w_l, p_l = [], [], [], []
        for dix in range(-M_half, M_half + 1):
            for diy in range(-M_half, M_half + 1):
                r2 = (dix * dx) ** 2 + (diy * dx) ** 2
                if r2 <= delta * delta + 1e-12:
                    w = math.exp(-4.0 * r2 / (delta * delta)) * self.vol
                    sx = dix * dx / delta
                    sy = diy * dx / delta
                    p = (1.0, sx, sy, sx * sx, sx * sy, sy * sy)
                    x0, x1 = max(0, -dix), min(nx, nx - dix)
                    y0, y1 = max(0, -diy), min(ny, ny - diy)
                    ii = idx_map[x0:x1, y0:y1].ravel()
                    jj = idx_map[x0 + dix:x1 + dix, y0 + diy:y1 + diy].ravel()
                    m_b = len(ii)
                    if m_b == 0:
                        continue
                    rows_l.append(ii)
                    cols_l.append(jj)
                    w_l.append(np.full(m_b, w, dtype=np.float64))
                    p_l.append(np.broadcast_to(p, (m_b, 6)))

        rows = np.concatenate(rows_l)
        cols = np.concatenate(cols_l)
        ws = np.concatenate(w_l)
        ps = np.vstack(p_l)

        # Direct-sum assembly of shape matrices A_i
        A = np.zeros((self.N, 6, 6), dtype=np.float64)
        for q in range(6):
            for r in range(q, 6):
                val = np.bincount(rows, weights=ws * ps[:, q] * ps[:, r], minlength=self.N)
                A[:, q, r] = val
                A[:, r, q] = val
        self.A = A
        self.Ainv = np.linalg.inv(A)

        inv_d = 1.0 / delta
        c0 = np.einsum("kq,kq->k", self.Ainv[rows, 0, :], ps) * ws
        cx = np.einsum("kq,kq->k", self.Ainv[rows, 1, :], ps) * (ws * inv_d)
        cy = np.einsum("kq,kq->k", self.Ainv[rows, 2, :], ps) * (ws * inv_d)

        # Sort once into canonical CSR with sorted column indices
        self.D0 = sp.csr_matrix((c0, (rows, cols)), shape=(self.N, self.N))
        self.D0.sort_indices()
        self.Dx = sp.csr_matrix((cx, (rows, cols)), shape=(self.N, self.N))
        self.Dx.sort_indices()
        self.Dy = sp.csr_matrix((cy, (rows, cols)), shape=(self.N, self.N))
        self.Dy.sort_indices()

        # Zero-copy CSC views for exact discrete adjoints (auto-reflect in-place .data edits!)
        self.D0T = self.D0.T
        self.DxT = self.Dx.T
        self.DyT = self.Dy.T

        # Per-nnz active mask (1 byte/nnz) so broken bonds stay zeroed on row rebuild
        self.csr_active = np.ones(self.D0.nnz, dtype=np.bool_)

    def operator_mem_mb(self) -> float:
        def csr_bytes(M):
            return M.data.nbytes + M.indices.nbytes + M.indptr.nbytes
        total = (
            self.A.nbytes
            + self.Ainv.nbytes
            + csr_bytes(self.D0)
            + csr_bytes(self.Dx)
            + csr_bytes(self.Dy)
            + self.csr_active.nbytes
        )
        return total / (1024 ** 2)

    def update_damaged_rows(self, affected_nodes: np.ndarray, broken_by_node: dict):
        """Zero out newly broken entries and recompute affected CSR rows in-place."""
        indptr = self.D0.indptr
        indices = self.D0.indices
        d0_data = self.D0.data
        dx_data = self.Dx.data
        dy_data = self.Dy.data
        pts = self.pts
        delta = self.delta
        inv_d = 1.0 / delta
        inv_d2 = 1.0 / (delta * delta)
        vol = self.vol

        for i in affected_nodes:
            s = indptr[i]
            e = indptr[i + 1]
            row_cols = indices[s:e]
            # Mark newly broken neighbors inactive via binary search on sorted row_cols
            js_brk = broken_by_node[int(i)]
            pos = np.searchsorted(row_cols, js_brk)
            self.csr_active[s + pos] = False

            act_mask = self.csr_active[s:e]
            d0_data[s:e] = 0.0
            dx_data[s:e] = 0.0
            dy_data[s:e] = 0.0

            act_cols = row_cols[act_mask]
            if len(act_cols) == 0:
                continue
            xi_x = pts[act_cols, 0] - pts[i, 0]
            xi_y = pts[act_cols, 1] - pts[i, 1]
            r2 = xi_x * xi_x + xi_y * xi_y
            w = np.exp(-4.0 * r2 * inv_d2) * vol
            sx = xi_x * inv_d
            sy = xi_y * inv_d
            # Shape (k_act, 6)
            P = np.column_stack([np.ones_like(sx), sx, sy, sx * sx, sx * sy, sy * sy])
            Ainv_i = self.Ainv[i, :3, :]  # (3, 6)
            # (3, k_act) = (3, 6) @ (6, k_act) * w
            coeffs = (Ainv_i @ P.T) * w[None, :]
            act_slots = s + np.where(act_mask)[0]
            d0_data[act_slots] = coeffs[0]
            dx_data[act_slots] = coeffs[1] * inv_d
            dy_data[act_slots] = coeffs[2] * inv_d

    def apply_derivs01(self, f: np.ndarray):
        return self.D0 @ f, self.Dx @ f, self.Dy @ f

    def apply_adj01(self, h0: np.ndarray, hx: np.ndarray, hy: np.ndarray):
        return self.D0T @ h0 + self.DxT @ hx + self.DyT @ hy


# ---------------------------------------------------------------------------
# Clean Shape-Matrix Update Kernels (one per scheme, zero cross-overhead)
# ---------------------------------------------------------------------------

def apply_bond_updates(
    scheme: str,
    A_curr: np.ndarray,
    Ainv: np.ndarray,
    cand_indices: np.ndarray,
    bonds: dict,
    kappa_refac: float,
    kappa_cap: float,
    csr_op: DirectCsrPddoOperator = None,
):
    """Apply candidate broken bonds with identical kappa_cap guard across all schemes.

    Returns (accepted_indices, n_refac, t_inv_only_s, t_csr_row_s).
    """
    if len(cand_indices) == 0:
        return np.empty(0, dtype=np.int32), 0, 0.0, 0.0

    cand_indices = np.unique(np.concatenate([cand_indices, bonds["rev"][cand_indices]]))
    bond_i = bonds["i"]
    bond_j = bonds["j"]
    bond_w = bonds["w"]
    bond_p = bonds["p"]

    nodes = np.unique(bond_i[cand_indices])
    accepted = []
    affected_nodes = []
    broken_by_node = {}
    n_refac = 0
    t_inv_only = 0.0

    for i in nodes:
        b_idx = cand_indices[bond_i[cand_indices] == i]
        k = len(b_idx)
        U = bond_p[b_idx].T  # (6, k)
        ws = bond_w[b_idx]
        A_cand = A_curr[i] - (U * ws) @ U.T
        eigs = np.linalg.eigvalsh(A_cand)

        if eigs[0] > 0.0 and (eigs[-1] / eigs[0] <= kappa_cap):
            A_curr[i] = A_cand
            cond_new = float(eigs[-1] / eigs[0])
            if scheme == "fft_woodbury":
                t0 = time.perf_counter()
                if cond_new > kappa_refac:
                    Ainv[i] = np.linalg.inv(A_cand)
                    n_refac += 1
                elif k == 1:
                    p = U[:, 0]
                    w = float(ws[0])
                    Ap = Ainv[i] @ p
                    denom = 1.0 - w * float(np.dot(p, Ap))
                    Ainv[i] = Ainv[i] + (w / denom) * np.outer(Ap, Ap)
                else:
                    C = -np.diag(ws)
                    Ai = Ainv[i]
                    AU = Ai @ U
                    cap = np.eye(k) + C @ (U.T @ AU)
                    Ainv[i] = Ai - AU @ np.linalg.solve(cap, C @ AU.T)
                t_inv_only += time.perf_counter() - t0
            elif scheme in ("fft_local_inv", "direct_csr_local"):
                t0 = time.perf_counter()
                Ainv[i] = np.linalg.inv(A_cand)
                t_inv_only += time.perf_counter() - t0
            # fft_global_inv performs one batched global inv after loop
            accepted.extend(b_idx.tolist())
            affected_nodes.append(int(i))
            broken_by_node[int(i)] = bond_j[b_idx]
        else:
            # Rank-1 fallback while staying below kappa_cap
            node_acc_j = []
            for b in b_idx:
                p = bond_p[b]
                w = float(bond_w[b])
                A_try = A_curr[i] - w * np.outer(p, p)
                et = np.linalg.eigvalsh(A_try)
                if et[0] > 0.0 and (et[-1] / et[0] <= kappa_cap):
                    cond_new = float(et[-1] / et[0])
                    if scheme == "fft_woodbury":
                        t0 = time.perf_counter()
                        if cond_new > kappa_refac:
                            Ainv[i] = np.linalg.inv(A_try)
                            n_refac += 1
                        else:
                            Ap = Ainv[i] @ p
                            denom = 1.0 - w * float(np.dot(p, Ap))
                            if abs(denom) <= 1e-12:
                                continue
                            Ainv[i] = Ainv[i] + (w / denom) * np.outer(Ap, Ap)
                        t_inv_only += time.perf_counter() - t0
                    elif scheme in ("fft_local_inv", "direct_csr_local"):
                        t0 = time.perf_counter()
                        Ainv[i] = np.linalg.inv(A_try)
                        t_inv_only += time.perf_counter() - t0
                    A_curr[i] = A_try
                    accepted.append(int(b))
                    node_acc_j.append(int(bond_j[b]))
            if len(node_acc_j) > 0:
                affected_nodes.append(int(i))
                broken_by_node[int(i)] = np.array(node_acc_j, dtype=np.int32)

    if scheme == "fft_global_inv" and len(accepted) > 0:
        t0 = time.perf_counter()
        Ainv[:] = np.linalg.inv(A_curr)
        t_inv_only += time.perf_counter() - t0

    t_csr_row = 0.0
    if scheme == "direct_csr_local" and csr_op is not None and len(affected_nodes) > 0:
        t0 = time.perf_counter()
        csr_op.update_damaged_rows(np.array(affected_nodes, dtype=np.int32), broken_by_node)
        t_csr_row = time.perf_counter() - t0

    return np.array(accepted, dtype=np.int32), n_refac, t_inv_only, t_csr_row


# ---------------------------------------------------------------------------
# Full End-to-End Kalthoff-Winkler Runner (identical physics across schemes)
# ---------------------------------------------------------------------------

def run_kalthoff_scheme(
    scheme: str,
    nx: int,
    ny: int,
    delta_factor: float,
    n_steps: int,
    bond_check_start: int,
    bond_check_interval: int,
    s_crit: float,
    cfg: dict,
    bonds_shared: dict,
    pts: np.ndarray,
    workers: int = 1,
):
    """Run one complete Kalthoff-Winkler simulation cleanly for a single scheme."""
    geom = cfg["geometry"]
    mat = cfg["material"]
    Lx, Ly = geom["Lx"], geom["Ly"]
    nx0, nx1 = geom["notch_x"]
    y_tip = Ly - geom["notch_length"]

    dx = Lx / (nx - 1)
    delta = delta_factor * dx
    N = nx * ny

    E, nu, rho = mat["E"], mat["nu"], mat["rho"]
    mu, lam, C11, C12 = plane_stress_constants(E, nu)
    cp = math.sqrt(C11 / rho)
    k_hg = 0.08 * C11 / (delta * delta)
    dt = 0.2 * dx / cp
    v0 = 16.5
    kappa_refac = 400.0
    kappa_cap = 2500.0

    # --- Phase 1: Operator setup + initial pre-notch bond breaking ---
    t_setup_start = time.perf_counter()
    if scheme == "direct_csr_local":
        op = DirectCsrPddoOperator(nx, ny, dx, delta, pts)
        csr_op = op
    else:
        op = FftPddoOperator(nx, ny, dx, delta, workers=workers)
        csr_op = None

    bond_active = np.ones(len(bonds_shared["i"]), dtype=np.bool_)
    n_broken_per_node = np.zeros(N, dtype=np.int32)

    notches = [
        (np.array([nx0 - 1e-7, y_tip]), np.array([nx0 - 1e-7, Ly + 1e-7])),
        (np.array([nx1 + 1e-7, y_tip]), np.array([nx1 + 1e-7, Ly + 1e-7])),
    ]
    init_mask = np.zeros(len(bonds_shared["i"]), dtype=np.bool_)
    for q1, q2 in notches:
        init_mask |= seg_cross_vec(pts[bonds_shared["i"]], pts[bonds_shared["j"]], q1, q2)

    acc0, _, _, _ = apply_bond_updates(
        scheme, op.A, op.Ainv, np.where(init_mask)[0], bonds_shared,
        kappa_refac, kappa_cap, csr_op=csr_op,
    )
    bond_active[acc0] = False
    np.add.at(n_broken_per_node, bonds_shared["i"][acc0], 1)
    init_broken_count = int(len(acc0))

    if scheme != "direct_csr_local":
        brk_idx = np.where(~bond_active)[0]
        op.set_broken_bonds(
            bonds_shared["i"][brk_idx],
            bonds_shared["j"][brk_idx],
            bonds_shared["w"][brk_idx],
            bonds_shared["p"][brk_idx],
        )
    t_setup_s = time.perf_counter() - t_setup_start

    # Impact zone & no-fail impact pad (identical to PR #9 Part C)
    is_impact = (pts[:, 1] >= Ly - 1e-9) & (pts[:, 0] >= nx0 - 1e-9) & (pts[:, 0] <= nx1 + 1e-9)
    near_impact = (
        (pts[bonds_shared["i"], 1] > Ly - 4.0 * dx)
        & (pts[bonds_shared["i"], 0] >= nx0 - 3.0 * dx)
        & (pts[bonds_shared["i"], 0] <= nx1 + 3.0 * dx)
    )
    checkable_static = ~near_impact

    u = np.zeros(N, dtype=np.float64)
    v = np.zeros(N, dtype=np.float64)
    vx = np.zeros(N, dtype=np.float64)
    vy = np.zeros(N, dtype=np.float64)

    # --- Phase 2: Explicit time-stepping loop with per-phase timing ---
    t_operator_s = 0.0
    t_bond_check_s = 0.0
    t_shape_update_s = 0.0
    t_shape_inv_only_s = 0.0
    t_csr_row_s = 0.0
    t_other_s = 0.0
    total_refac = 0
    n_break_events = 0

    b_i = bonds_shared["i"]
    b_j = bonds_shared["j"]
    b_dx = bonds_shared["dx"]
    b_dy = bonds_shared["dy"]
    b_inv_r2 = 1.0 / (bonds_shared["r"] ** 2)

    t_sim_start = time.perf_counter()
    for step in range(n_steps):
        t0 = time.perf_counter()
        u0, ux, uy = op.apply_derivs01(u)
        v0s, vx_s, vy_s = op.apply_derivs01(v)
        sxx = C11 * ux + C12 * vy_s
        syy = C12 * ux + C11 * vy_s
        sxy = mu * (uy + vx_s)
        ru = u - u0
        rv = v - v0s
        fx = -op.apply_adj01(-k_hg * ru, sxx, sxy) - k_hg * ru
        fy = -op.apply_adj01(-k_hg * rv, sxy, syy) - k_hg * rv
        t1 = time.perf_counter()
        t_operator_s += t1 - t0

        vx += (dt / rho) * fx
        vy += (dt / rho) * fy
        vy[is_impact] = -v0
        vx[is_impact] = 0.0
        u += dt * vx
        v += dt * vy
        t2 = time.perf_counter()
        t_other_s += t2 - t1

        if step >= bond_check_start and step % bond_check_interval == 0:
            tc0 = time.perf_counter()
            act_idx = np.where(bond_active & checkable_static)[0]
            du = u[b_j[act_idx]] - u[b_i[act_idx]]
            dv = v[b_j[act_idx]] - v[b_i[act_idx]]
            stretch = (du * b_dx[act_idx] + dv * b_dy[act_idx]) * b_inv_r2[act_idx]
            to_break = act_idx[stretch > s_crit]
            tc1 = time.perf_counter()
            t_bond_check_s += tc1 - tc0

            if len(to_break) > 0:
                tu0 = time.perf_counter()
                acc, rc, t_inv, t_row = apply_bond_updates(
                    scheme, op.A, op.Ainv, to_break, bonds_shared,
                    kappa_refac, kappa_cap, csr_op=csr_op,
                )
                if len(acc) > 0:
                    n_break_events += 1
                    total_refac += rc
                    bond_active[acc] = False
                    np.add.at(n_broken_per_node, b_i[acc], 1)
                    if scheme != "direct_csr_local":
                        brk_idx = np.where(~bond_active)[0]
                        op.set_broken_bonds(
                            b_i[brk_idx], b_j[brk_idx],
                            bonds_shared["w"][brk_idx], bonds_shared["p"][brk_idx],
                        )
                tu1 = time.perf_counter()
                t_shape_update_s += tu1 - tu0
                t_shape_inv_only_s += t_inv
                t_csr_row_s += t_row

    t_sim_s = time.perf_counter() - t_sim_start
    t_e2e_s = t_setup_s + t_sim_s

    dmg_final = n_broken_per_node / np.maximum(bonds_shared["n_bonds_per_node"], 1)
    left_crack = (pts[:, 1] < y_tip - dx) & (pts[:, 0] < nx0) & (dmg_final > 0.12)
    right_crack = (pts[:, 1] < y_tip - dx) & (pts[:, 0] > nx1) & (dmg_final > 0.12)

    def crack_angle(mask, tip_x, tip_y, sign_x):
        if int(np.sum(mask)) < 3:
            return float("nan")
        dx_c = sign_x * (pts[mask, 0] - tip_x)
        dy_c = tip_y - pts[mask, 1]
        return float(np.degrees(np.arctan2(np.sum(dx_c * dy_c), np.sum(dy_c * dy_c))))

    return {
        "scheme": scheme,
        "workers": workers if scheme != "direct_csr_local" else 1,
        "nx": nx,
        "ny": ny,
        "N": N,
        "delta_factor": delta_factor,
        "m_nbr": bonds_shared["m_nbr"],
        "n_steps": n_steps,
        "final_time_us": n_steps * dt * 1e6,
        "init_broken_bonds": init_broken_count,
        "final_broken_bonds": int(np.sum(~bond_active)),
        "new_broken_bonds": int(np.sum(~bond_active)) - init_broken_count,
        "final_damaged_nodes": int(np.sum(n_broken_per_node > 0)),
        "n_break_events": n_break_events,
        "total_refac": total_refac,
        "left_crack_angle_deg": crack_angle(left_crack, nx0, y_tip, -1.0),
        "right_crack_angle_deg": crack_angle(right_crack, nx1, y_tip, 1.0),
        "operator_mem_mb": op.operator_mem_mb(),
        "bond_table_mem_mb": bonds_shared["mem_mb"],
        "setup_s": t_setup_s,
        "operator_s": t_operator_s,
        "bond_check_s": t_bond_check_s,
        "shape_update_s": t_shape_update_s,
        "shape_inv_only_s": t_shape_inv_only_s,
        "csr_row_update_s": t_csr_row_s,
        "other_step_s": t_other_s,
        "total_sim_s": t_sim_s,
        "total_e2e_s": t_e2e_s,
        "ms_per_step_operator": 1e3 * t_operator_s / n_steps,
        "ms_per_step_total": 1e3 * t_sim_s / n_steps,
        "op_plus_update_s": t_setup_s + t_operator_s + t_shape_update_s,
    }, (u, v, dmg_final)


def make_grid_pts(nx: int, ny: int, Lx: float, Ly: float):
    xs = np.linspace(0.0, Lx, nx)
    ys = np.linspace(0.0, Ly, ny)
    X, Y = np.meshgrid(xs, ys, indexing="ij")
    return xs, ys, np.stack([X.ravel(), Y.ravel()], axis=-1)


# ---------------------------------------------------------------------------
# Part A: Exact PR #9 Kalthoff-Winkler End-to-End Comparison
# ---------------------------------------------------------------------------

def run_part_a(cfg: dict):
    print("\n=== [Part A] PR #9 Kalthoff-Winkler End-to-End Benchmark (101x51, delta/dx=3.01, 480 steps) ===")
    pa = cfg["part_a_pr9_baseline"]
    nx, ny = pa["nx"], pa["ny"]
    Lx, Ly = cfg["geometry"]["Lx"], cfg["geometry"]["Ly"]
    dx = Lx / (nx - 1)
    delta = pa["delta_factor"] * dx
    _, _, pts = make_grid_pts(nx, ny, Lx, Ly)
    bonds = build_grid_bonds(nx, ny, dx, delta)

    # Warm up FFT / BLAS once (untimed)
    _ = run_kalthoff_scheme(
        "fft_woodbury", nx, ny, pa["delta_factor"], 10, 10, 2, pa["s_crit"],
        cfg, bonds, pts, workers=1,
    )

    runs = {}
    fields = {}
    for label, scheme, workers in [
        ("fft_woodbury_1t", "fft_woodbury", pa["fft_primary_workers"]),
        ("fft_local_inv_1t", "fft_local_inv", pa["fft_primary_workers"]),
        ("fft_global_inv_1t", "fft_global_inv", pa["fft_primary_workers"]),
        ("direct_csr_local", "direct_csr_local", 1),
        ("fft_woodbury_mt", "fft_woodbury", pa["fft_multithread_workers"]),
    ]:
        res, fld = run_kalthoff_scheme(
            scheme, nx, ny, pa["delta_factor"], pa["n_steps"],
            pa["bond_check_start_step"], pa["bond_check_interval"], pa["s_crit"],
            cfg, bonds, pts, workers=workers,
        )
        runs[label] = res
        fields[label] = fld

    # Verify exact machine-precision trajectory equivalence against Direct CSR PDDO
    u_ref, v_ref, _ = fields["direct_csr_local"]
    norm_ref = math.hypot(float(np.linalg.norm(u_ref)), float(np.linalg.norm(v_ref)))
    equiv = {}
    for label in ("fft_woodbury_1t", "fft_local_inv_1t", "fft_global_inv_1t", "fft_woodbury_mt"):
        u_s, v_s, _ = fields[label]
        err = math.hypot(float(np.linalg.norm(u_s - u_ref)), float(np.linalg.norm(v_s - v_ref))) / norm_ref
        equiv[label] = err
        assert err < 1e-11, f"Trajectory mismatch for {label}: {err:.2e}"
        assert runs[label]["final_broken_bonds"] == runs["direct_csr_local"]["final_broken_bonds"], (
            f"Broken bond mismatch for {label}: {runs[label]['final_broken_bonds']} vs "
            f"{runs['direct_csr_local']['final_broken_bonds']}"
        )

    for label, r in runs.items():
        pct_op = 100.0 * r["operator_s"] / r["total_e2e_s"]
        pct_upd = 100.0 * r["shape_update_s"] / r["total_e2e_s"]
        pct_chk = 100.0 * r["bond_check_s"] / r["total_e2e_s"]
        print(
            f"  {label:18s}: e2e={r['total_e2e_s']:.3f}s "
            f"(setup={r['setup_s']*1e3:5.1f}ms, op={r['operator_s']:.3f}s [{pct_op:4.1f}%], "
            f"chk={r['bond_check_s']*1e3:5.1f}ms [{pct_chk:4.1f}%], "
            f"upd={r['shape_update_s']*1e3:5.1f}ms [{pct_upd:4.1f}%], inv={r['shape_inv_only_s']*1e3:5.1f}ms), "
            f"mem={r['operator_mem_mb']:.2f}MB, brk={r['final_broken_bonds']}"
        )
    print(f"  Exact trajectory equivalence vs direct_csr_local: "
          + ", ".join(f"{k}={v:.2e}" for k, v in equiv.items()))

    return {
        "runs": runs,
        "trajectory_rel_err_vs_direct_csr": equiv,
    }


# ---------------------------------------------------------------------------
# Part B: Horizon-Ratio Sweep on Full Kalthoff-Winkler Crack Propagation
# ---------------------------------------------------------------------------

def run_part_b(cfg: dict):
    print("\n=== [Part B] Horizon-Ratio Sweep on Full Kalthoff-Winkler (101x51, 240 steps) ===")
    pb = cfg["part_b_horizon_sweep"]
    nx, ny = pb["nx"], pb["ny"]
    Lx, Ly = cfg["geometry"]["Lx"], cfg["geometry"]["Ly"]
    dx = Lx / (nx - 1)
    _, _, pts = make_grid_pts(nx, ny, Lx, Ly)

    records = []
    for df in pb["delta_factors"]:
        delta = df * dx
        bonds = build_grid_bonds(nx, ny, dx, delta)
        entry = {"delta_factor": df, "m_nbr": bonds["m_nbr"], "schemes": {}}
        fields = {}
        for scheme in ("fft_woodbury", "fft_local_inv", "fft_global_inv", "direct_csr_local"):
            res, fld = run_kalthoff_scheme(
                scheme, nx, ny, df, pb["n_steps"],
                pb["bond_check_start_step"], pb["bond_check_interval"], pb["s_crit"],
                cfg, bonds, pts, workers=pb["fft_primary_workers"],
            )
            entry["schemes"][scheme] = res
            fields[scheme] = fld

        u_ref, v_ref, _ = fields["direct_csr_local"]
        u_wb, v_wb, _ = fields["fft_woodbury"]
        norm_ref = math.hypot(float(np.linalg.norm(u_ref)), float(np.linalg.norm(v_ref)))
        rel_err = math.hypot(float(np.linalg.norm(u_wb - u_ref)), float(np.linalg.norm(v_wb - v_ref))) / norm_ref
        assert rel_err < 1e-10, f"Part B mismatch at delta/dx={df}: {rel_err:.2e}"

        r_wb = entry["schemes"]["fft_woodbury"]
        r_loc = entry["schemes"]["fft_local_inv"]
        r_csr = entry["schemes"]["direct_csr_local"]
        entry["rel_err_wb_vs_csr"] = rel_err
        entry["speedup_e2e_wb_vs_csr"] = r_csr["total_e2e_s"] / r_wb["total_e2e_s"]
        entry["speedup_e2e_loc_vs_csr"] = r_csr["total_e2e_s"] / r_loc["total_e2e_s"]
        entry["speedup_op_wb_vs_csr"] = r_csr["operator_s"] / r_wb["operator_s"]
        entry["speedup_setup_wb_vs_csr"] = r_csr["setup_s"] / r_wb["setup_s"]
        entry["mem_ratio_csr_over_fft"] = r_csr["operator_mem_mb"] / r_wb["operator_mem_mb"]
        records.append(entry)

        print(
            f"  delta/dx={df:4.2f} (M_nbr={bonds['m_nbr']:3d}, new_brk={r_wb['new_broken_bonds']:4d}): "
            f"FFT+WB={r_wb['total_e2e_s']:.3f}s, FFT+Loc={r_loc['total_e2e_s']:.3f}s, "
            f"CSR={r_csr['total_e2e_s']:.3f}s | "
            f"e2e={entry['speedup_e2e_wb_vs_csr']:.2f}x, op={entry['speedup_op_wb_vs_csr']:.2f}x, "
            f"mem={entry['mem_ratio_csr_over_fft']:.1f}x, err={rel_err:.2e}"
        )

    return {"records": records}


# ---------------------------------------------------------------------------
# Part C: Grid-Size Scaling Sweep (delta/dx=3.01 and delta/dx=8.01)
# ---------------------------------------------------------------------------

def run_part_c(cfg: dict):
    print("\n=== [Part C] Grid-Size Scaling on Full Kalthoff-Winkler (160 steps) ===")
    pc = cfg["part_c_grid_scaling"]
    Lx, Ly = cfg["geometry"]["Lx"], cfg["geometry"]["Ly"]

    by_delta = {}
    for df in pc["delta_factors"]:
        print(f"  -- delta/dx = {df} --")
        rows = []
        for nx, ny in pc["grids"]:
            dx = Lx / (nx - 1)
            delta = df * dx
            _, _, pts = make_grid_pts(nx, ny, Lx, Ly)
            bonds = build_grid_bonds(nx, ny, dx, delta)
            entry = {"nx": nx, "ny": ny, "N": nx * ny, "delta_factor": df, "m_nbr": bonds["m_nbr"], "schemes": {}}
            fields = {}
            for scheme in ("fft_woodbury", "fft_local_inv", "fft_global_inv", "direct_csr_local"):
                res, fld = run_kalthoff_scheme(
                    scheme, nx, ny, df, pc["n_steps"],
                    pc["bond_check_start_step"], pc["bond_check_interval"], pc["s_crit"],
                    cfg, bonds, pts, workers=pc["fft_primary_workers"],
                )
                entry["schemes"][scheme] = res
                fields[scheme] = fld

            u_ref, v_ref, _ = fields["direct_csr_local"]
            u_wb, v_wb, _ = fields["fft_woodbury"]
            norm_ref = math.hypot(float(np.linalg.norm(u_ref)), float(np.linalg.norm(v_ref)))
            rel_err = math.hypot(float(np.linalg.norm(u_wb - u_ref)), float(np.linalg.norm(v_wb - v_ref))) / norm_ref
            assert rel_err < 1e-10, f"Part C mismatch at {nx}x{ny}, df={df}: {rel_err:.2e}"

            r_wb = entry["schemes"]["fft_woodbury"]
            r_loc = entry["schemes"]["fft_local_inv"]
            r_glb = entry["schemes"]["fft_global_inv"]
            r_csr = entry["schemes"]["direct_csr_local"]
            entry["rel_err_wb_vs_csr"] = rel_err
            entry["speedup_e2e_wb_vs_csr"] = r_csr["total_e2e_s"] / r_wb["total_e2e_s"]
            entry["speedup_op_wb_vs_csr"] = r_csr["operator_s"] / r_wb["operator_s"]
            entry["mem_ratio_csr_over_fft"] = r_csr["operator_mem_mb"] / r_wb["operator_mem_mb"]
            rows.append(entry)

            print(
                f"    {nx:3d}x{ny:<3d} (N={nx*ny:5d}, brk={r_wb['final_broken_bonds']:5d}): "
                f"FFT+WB={r_wb['total_e2e_s']:.3f}s, FFT+Loc={r_loc['total_e2e_s']:.3f}s, "
                f"FFT+Glb={r_glb['total_e2e_s']:.3f}s, CSR={r_csr['total_e2e_s']:.3f}s | "
                f"e2e={entry['speedup_e2e_wb_vs_csr']:.2f}x, op={entry['speedup_op_wb_vs_csr']:.2f}x, "
                f"err={rel_err:.2e}"
            )
        by_delta[str(df)] = rows

    return {"by_delta": by_delta}


# ---------------------------------------------------------------------------
# Part D: Shape-Matrix Update Micro-Benchmark (Woodbury vs Local Inv)
# ---------------------------------------------------------------------------

def run_part_d(cfg: dict):
    print("\n=== [Part D] Shape-Matrix Inverse Update Micro-Benchmark (Woodbury vs np.linalg.inv) ===")
    pd = cfg["part_d_woodbury_micro"]
    rng = np.random.default_rng(pd["seed"])
    nrep = pd["repeats"]
    rows = []

    for m in pd["basis_sizes"]:
        B = rng.standard_normal((m, m))
        A = B.T @ B + 10.0 * np.eye(m)
        Ainv = np.linalg.inv(A)
        for k in pd["ranks"]:
            U = rng.standard_normal((m, k)) * 0.1
            ws = np.full(k, 0.5)
            A_new = A - (U * ws) @ U.T
            # Warmup
            _ = np.linalg.inv(A_new)

            t0 = time.perf_counter()
            if k == 1:
                p = U[:, 0]
                w = float(ws[0])
                for _ in range(nrep):
                    Ap = Ainv @ p
                    denom = 1.0 - w * float(np.dot(p, Ap))
                    res_wb = Ainv + (w / denom) * np.outer(Ap, Ap)
            else:
                C = -np.diag(ws)
                I_k = np.eye(k)
                for _ in range(nrep):
                    AU = Ainv @ U
                    cap = I_k + C @ (U.T @ AU)
                    res_wb = Ainv - AU @ np.linalg.solve(cap, C @ AU.T)
            t_wb_us = (time.perf_counter() - t0) / nrep * 1e6

            t0 = time.perf_counter()
            for _ in range(nrep):
                res_inv = np.linalg.inv(A_new)
            t_inv_us = (time.perf_counter() - t0) / nrep * 1e6

            err = float(np.linalg.norm(res_wb - res_inv) / np.linalg.norm(res_inv))
            speedup = t_inv_us / t_wb_us
            rows.append({
                "m": m,
                "k": k,
                "woodbury_us": t_wb_us,
                "direct_inv_us": t_inv_us,
                "speedup_inv_over_wb": speedup,
                "rel_err": err,
            })
            print(f"  m={m:2d}, k={k}: wb={t_wb_us:5.2f}us, inv={t_inv_us:5.2f}us, ratio={speedup:.2f}x, err={err:.1e}")
    return {"records": rows}


# ---------------------------------------------------------------------------
# 6-Panel Publication Figure (2x3)
# ---------------------------------------------------------------------------

def make_figure(res_a: dict, res_b: dict, res_c: dict, res_d: dict):
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.size": 9.2,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.2,
        "legend.fontsize": 7.8,
        "xtick.labelsize": 8.3,
        "ytick.labelsize": 8.3,
    })

    fig, axes = plt.subplots(2, 3, figsize=(16.0, 9.0), dpi=220)

    # Panel (a): Part A stacked bar breakdown (PR #9 exact baseline 101x51, delta/dx=3.01, 480 steps)
    ax = axes[0, 0]
    order_a = [
        ("fft_woodbury_1t", "FFT+WB\n(1T)"),
        ("fft_local_inv_1t", "FFT+Local\n(1T)"),
        ("fft_global_inv_1t", "FFT+Global\n(1T)"),
        ("direct_csr_local", "Direct CSR\n(1T)"),
        ("fft_woodbury_mt", "FFT+WB\n(8T)"),
    ]
    x = np.arange(len(order_a))
    setup_v = np.array([res_a["runs"][k]["setup_s"] for k, _ in order_a])
    op_v = np.array([res_a["runs"][k]["operator_s"] for k, _ in order_a])
    chk_v = np.array([res_a["runs"][k]["bond_check_s"] for k, _ in order_a])
    upd_v = np.array([res_a["runs"][k]["shape_update_s"] for k, _ in order_a])
    oth_v = np.array([res_a["runs"][k]["other_step_s"] for k, _ in order_a])

    ax.bar(x, setup_v, label="Setup", color="#4e79a7")
    ax.bar(x, op_v, bottom=setup_v, label="PDE Operator", color="#f28e2b")
    ax.bar(x, chk_v, bottom=setup_v + op_v, label="Bond Check", color="#76b7b2")
    ax.bar(x, upd_v, bottom=setup_v + op_v + chk_v, label=r"$A_i^{-1}$ / Row Update", color="#e15759")
    ax.bar(x, oth_v, bottom=setup_v + op_v + chk_v + upd_v, label="Time Integration", color="#bab0ac")
    totals = setup_v + op_v + chk_v + upd_v + oth_v
    for xi, tot in zip(x, totals):
        ax.text(xi, tot + 0.03, f"{tot:.2f}s", ha="center", va="bottom", fontsize=8.0, fontweight="bold")
    ax.set_xticks(x)
    ax.set_xticklabels([lbl for _, lbl in order_a])
    ax.set_ylabel("End-to-End Wall Time (s)")
    ax.set_title(r"(a) PR #9 Baseline ($101{\times}51$, $\delta/\Delta x=3.01$, 480 steps)")
    ax.set_ylim(0, max(totals) * 1.18)
    ax.grid(axis="y", alpha=0.3)
    ax.legend(loc="upper left", ncol=2, frameon=True)

    # Panel (b): Part B Horizon sweep — End-to-End wall time vs delta/dx
    ax = axes[0, 1]
    recs_b = res_b["records"]
    dfs = [r["delta_factor"] for r in recs_b]
    t_wb_b = [r["schemes"]["fft_woodbury"]["total_e2e_s"] for r in recs_b]
    t_loc_b = [r["schemes"]["fft_local_inv"]["total_e2e_s"] for r in recs_b]
    t_glb_b = [r["schemes"]["fft_global_inv"]["total_e2e_s"] for r in recs_b]
    t_csr_b = [r["schemes"]["direct_csr_local"]["total_e2e_s"] for r in recs_b]

    ax.plot(dfs, t_csr_b, "s-", color="#d62728", lw=2.0, ms=6, label="Direct CSR + Local")
    ax.plot(dfs, t_glb_b, "^--", color="#9467bd", lw=1.6, ms=5.5, label="FFT-PDDO + Global Inv")
    ax.plot(dfs, t_wb_b, "o-", color="#1f77b4", lw=2.0, ms=6, label="FFT-PDDO + Woodbury")
    ax.plot(dfs, t_loc_b, "x:", color="#2ca02c", lw=1.8, ms=6.5, label="FFT-PDDO + Local Inv")
    ax.set_xlabel(r"Horizon Ratio $\delta / \Delta x$")
    ax.set_ylabel("End-to-End Wall Time (s)")
    ax.set_title(r"(b) End-to-End Cost vs Horizon ($101{\times}51$, 240 steps)")
    ax.grid(True, alpha=0.3)
    ax.legend(loc="upper left", frameon=True)

    # Panel (c): Part B Speedup & Memory ratio vs delta/dx
    ax = axes[0, 2]
    sp_e2e = [r["speedup_e2e_wb_vs_csr"] for r in recs_b]
    sp_op = [r["speedup_op_wb_vs_csr"] for r in recs_b]
    mem_rat = [r["mem_ratio_csr_over_fft"] for r in recs_b]
    ax.axhline(1.0, color="k", ls="--", lw=1.0, alpha=0.6)
    ax.plot(dfs, sp_e2e, "o-", color="#1f77b4", lw=2.0, ms=6, label="End-to-End Speedup (CSR / FFT+WB)")
    ax.plot(dfs, sp_op, "s-", color="#ff7f0e", lw=2.0, ms=6, label="PDE Operator Speedup (CSR / FFT+WB)")
    ax.set_xlabel(r"Horizon Ratio $\delta / \Delta x$")
    ax.set_ylabel("Speedup Ratio (FFT-PDDO over Direct CSR)")
    ax.set_title(r"(c) 2D Crossover & Memory Ratio ($101{\times}51$)")
    ax.grid(True, alpha=0.3)
    ax2 = ax.twinx()
    ax2.plot(dfs, mem_rat, "d--", color="#2ca02c", lw=1.6, ms=5.5, label="Operator Memory Ratio (CSR / FFT)")
    ax2.set_ylabel("Operator Memory Ratio (CSR / FFT)", color="#2ca02c")
    ax2.tick_params(axis="y", labelcolor="#2ca02c")
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True)

    # Panel (d): Part C Grid scaling at delta/dx = 8.01 (log-log)
    ax = axes[1, 0]
    rows_8 = res_c["by_delta"]["8.01"]
    Ns = [r["N"] for r in rows_8]
    ax.loglog(Ns, [r["schemes"]["direct_csr_local"]["total_e2e_s"] for r in rows_8], "s-", color="#d62728", lw=2.0, ms=6, label="Direct CSR + Local")
    ax.loglog(Ns, [r["schemes"]["fft_global_inv"]["total_e2e_s"] for r in rows_8], "^--", color="#9467bd", lw=1.6, ms=5.5, label="FFT-PDDO + Global Inv")
    ax.loglog(Ns, [r["schemes"]["fft_woodbury"]["total_e2e_s"] for r in rows_8], "o-", color="#1f77b4", lw=2.0, ms=6, label="FFT-PDDO + Woodbury")
    ax.loglog(Ns, [r["schemes"]["fft_local_inv"]["total_e2e_s"] for r in rows_8], "x:", color="#2ca02c", lw=1.8, ms=6.5, label="FFT-PDDO + Local Inv")
    ax.set_xlabel("Number of Particles $N$")
    ax.set_ylabel("End-to-End Wall Time (s)")
    ax.set_title(r"(d) Grid Scaling at $\delta/\Delta x = 8.01$ (160 steps)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="upper left", frameon=True)

    # Panel (e): Part C Grid scaling at delta/dx = 3.01 (log-log)
    ax = axes[1, 1]
    rows_3 = res_c["by_delta"]["3.01"]
    Ns3 = [r["N"] for r in rows_3]
    ax.loglog(Ns3, [r["schemes"]["direct_csr_local"]["total_e2e_s"] for r in rows_3], "s-", color="#d62728", lw=2.0, ms=6, label="Direct CSR + Local")
    ax.loglog(Ns3, [r["schemes"]["fft_global_inv"]["total_e2e_s"] for r in rows_3], "^--", color="#9467bd", lw=1.6, ms=5.5, label="FFT-PDDO + Global Inv")
    ax.loglog(Ns3, [r["schemes"]["fft_woodbury"]["total_e2e_s"] for r in rows_3], "o-", color="#1f77b4", lw=2.0, ms=6, label="FFT-PDDO + Woodbury")
    ax.loglog(Ns3, [r["schemes"]["fft_local_inv"]["total_e2e_s"] for r in rows_3], "x:", color="#2ca02c", lw=1.8, ms=6.5, label="FFT-PDDO + Local Inv")
    ax.set_xlabel("Number of Particles $N$")
    ax.set_ylabel("End-to-End Wall Time (s)")
    ax.set_title(r"(e) Grid Scaling at $\delta/\Delta x = 3.01$ (160 steps)")
    ax.grid(True, which="both", alpha=0.3)
    ax.legend(loc="upper left", frameon=True)

    # Panel (f): Part D Woodbury vs Direct np.linalg.inv micro-benchmark across basis size m
    ax = axes[1, 2]
    recs_d = res_d["records"]
    ms = sorted({r["m"] for r in recs_d})
    for k, col, mk in [(1, "#1f77b4", "o-"), (2, "#ff7f0e", "s-"), (4, "#2ca02c", "^-")]:
        vals = [r["speedup_inv_over_wb"] for r in recs_d if r["k"] == k]
        ax.plot(ms, vals, mk, color=col, lw=2.0, ms=6, label=f"Rank $k={k}$ (inv / Woodbury)")
    ax.axhline(1.0, color="k", ls="--", lw=1.0, alpha=0.6)
    ax.set_xticks(ms)
    ax.set_xticklabels(["6\n(2D p=2)", "10\n(3D p=2)", "15\n(2D p=4)", "20\n(3D p=3)"])
    ax.set_xlabel("Shape-Matrix Dimension $m$")
    ax.set_ylabel(r"Speedup ($t_{\mathrm{inv}} / t_{\mathrm{Woodbury}}$)")
    ax.set_title(r"(f) Local $A_i^{-1}$ Update: Woodbury vs Direct Inv")
    ax.grid(True, alpha=0.3)
    ax.legend(loc="upper left", frameon=True)

    fig.suptitle(
        "End-to-End Crack Propagation Cost Benchmark: 2D FFT-PDDO (Woodbury / Local / Global) vs Direct CSR PDDO",
        fontsize=12.0, fontweight="bold", y=0.985,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.96])

    png_path = RESULTS_DIR / "crack_propagation_e2e.png"
    pdf_path = RESULTS_DIR / "crack_propagation_e2e.pdf"
    fig.savefig(png_path, dpi=220)
    fig.savefig(pdf_path)
    plt.close(fig)
    print(f"\nSaved figure: {png_path} and {pdf_path}")


def main():
    with open(CONFIG_PATH, "r", encoding="utf-8") as f:
        cfg = json.load(f)

    t_all_start = time.perf_counter()
    hw = collect_hardware_info()
    print(f"Hardware: {hw['cpu_model']} ({hw['cpu_count_logical']} logical CPUs, {hw['ram_total_gb']} GB RAM)")

    res_a = run_part_a(cfg)
    res_b = run_part_b(cfg)
    res_c = run_part_c(cfg)
    res_d = run_part_d(cfg)

    make_figure(res_a, res_b, res_c, res_d)

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    out = {
        "config_path": "scripts/configs/crack_propagation_e2e_config.json",
        "hardware": hw,
        "total_benchmark_wall_time_s": time.perf_counter() - t_all_start,
        "part_a_pr9_baseline": res_a,
        "part_b_horizon_sweep": res_b,
        "part_c_grid_scaling": res_c,
        "part_d_woodbury_micro": res_d,
    }
    out_path = RESULTS_DIR / "crack_propagation_e2e_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved results: {out_path} (total runtime {out['total_benchmark_wall_time_s']:.1f}s)")


if __name__ == "__main__":
    main()
