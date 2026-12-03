"""Fair computational efficiency benchmark: FFT-PDDO vs Sparse CSR Direct PDDO.

Compares against a vectorized C-level SciPy CSR sparse direct PDDO baseline
(NOT naive O(N^2)), measuring:
  1. Setup time (shape matrix A_i + inverse + operator precomputation)
  2. Single operator application (matvec) time (1 explicit step / 1 GMRES iter)
  3. Peak operator memory footprint (CSR matrix vs matrix-free FFT-PDDO)
  4. Total time for 100 explicit PDE time steps (setup + 100 matvecs)

Benchmarks:
  - Benchmark A: 2D grid (128x128 = 16,384 nodes, m=6 quadratic basis),
    sweeping horizon ratio delta/dx in {3, 5, 8, 12, 16}
  - Benchmark B: 2D grid scaling (64x64, 128x128, 256x256) at delta/dx = 10
  - Benchmark C: 1D grid (N = 8192, m=5 quartic basis),
    sweeping horizon ratio delta/dx in {4, 10, 25, 50}
"""

import math
import time
import numpy as np
from scipy.sparse import csr_matrix


def next_pow2(k):
    p = 1
    while p < k:
        p *= 2
    return p


# ---------------------------------------------------------------------------
# 2D Benchmarks (L-shaped / rectangular domain with truncated boundaries)
# ---------------------------------------------------------------------------

def build_2d_direct_csr(nx, ny, dx, delta):
    """Vectorized neighbor-offset assembly of direct 2D PDDO (m=6) into SciPy CSR."""
    t0 = time.perf_counter()
    N = nx * ny
    m = 6
    vol = dx * dx
    M_half = int(math.floor(delta / dx + 1e-12))

    # Relative offsets inside horizon disk
    offs = []
    for ox in range(-M_half, M_half + 1):
        for oy in range(-M_half, M_half + 1):
            r2 = (ox * dx) ** 2 + (oy * dx) ** 2
            if r2 <= delta ** 2 + 1e-12:
                w = math.exp(-4.0 * r2 / (delta ** 2)) * vol
                sx = ox * dx / delta
                sy = oy * dx / delta
                p = np.array([1.0, sx, sy, sx * sx, sx * sy, sy * sy])
                offs.append((ox, oy, w, p))
    M_nbr = len(offs)

    # Assemble A_i (N, 6, 6) over valid in-bounds pairs
    A = np.zeros((nx, ny, m, m))
    for ox, oy, w, p in offs:
        pp = np.outer(p, p) * w
        ix0, ix1 = max(0, -ox), min(nx, nx - ox)
        iy0, iy1 = max(0, -oy), min(ny, ny - oy)
        A[ix0:ix1, iy0:iy1] += pp

    A_inv = np.linalg.inv(A.reshape(N, m, m))
    b_lap = np.array([0.0, 0.0, 0.0, 2.0 / (delta ** 2), 0.0, 2.0 / (delta ** 2)])
    # a_i = A_i^{-1} b_lap -> (N, m)
    a_coeff = (A_inv @ b_lap).reshape(nx, ny, m)

    # Assemble CSR matrix for D_laplace directly
    rows_list, cols_list, vals_list = [], [], []
    grid_id = np.arange(N, dtype=np.int32).reshape(nx, ny)
    for ox, oy, w, p in offs:
        ix0, ix1 = max(0, -ox), min(nx, nx - ox)
        iy0, iy1 = max(0, -oy), min(ny, ny - oy)
        r_idx = grid_id[ix0:ix1, iy0:iy1].ravel()
        c_idx = grid_id[ix0 + ox:ix1 + ox, iy0 + oy:iy1 + oy].ravel()
        # g^lap(xi) * vol = (a_i . p) * w
        v = (a_coeff[ix0:ix1, iy0:iy1] @ p).ravel() * w
        rows_list.append(r_idx)
        cols_list.append(c_idx)
        vals_list.append(v)

    rows = np.concatenate(rows_list)
    cols = np.concatenate(cols_list)
    vals = np.concatenate(vals_list)
    K_csr = csr_matrix((vals, (rows, cols)), shape=(N, N))
    t_setup = time.perf_counter() - t0
    mem_bytes = K_csr.data.nbytes + K_csr.indices.nbytes + K_csr.indptr.nbytes
    return K_csr, t_setup, mem_bytes, M_nbr


def build_2d_fft(nx, ny, dx, delta):
    """2D FFT-PDDO setup (m=6) using zero-padded rfft2."""
    t0 = time.perf_counter()
    N = nx * ny
    m = 6
    vol = dx * dx
    M_half = int(math.floor(delta / dx + 1e-12))
    Nx_pad = next_pow2(nx + 2 * M_half)
    Ny_pad = next_pow2(ny + 2 * M_half)

    chi_pad = np.zeros((Nx_pad, Ny_pad))
    chi_pad[:nx, :ny] = 1.0
    chi_hat = np.fft.rfft2(chi_pad)

    ox = np.arange(Nx_pad)
    oy = np.arange(Ny_pad)
    sx_idx = np.where(ox <= Nx_pad // 2, ox, ox - Nx_pad) * dx
    sy_idx = np.where(oy <= Ny_pad // 2, oy, oy - Ny_pad) * dx
    KX, KY = np.meshgrid(sx_idx, sy_idx, indexing="ij")
    KR2 = KX ** 2 + KY ** 2
    w_k = np.where(KR2 <= delta ** 2 + 1e-12, np.exp(-4.0 * KR2 / (delta ** 2)) * vol, 0.0)
    ksx, ksy = KX / delta, KY / delta
    basis_k = [np.ones_like(ksx), ksx, ksy, ksx ** 2, ksx * ksy, ksy ** 2]

    # Precompute conjugated kernel spectra for moments (m=6)
    K_mom_conj = np.stack([np.conj(np.fft.rfft2(bk * w_k)) for bk in basis_k], axis=0)

    # Unique monomial powers for 2D quadratic shape matrix (degree <= 4: 15 unique instead of 36!)
    # (px, py) with px + py <= 4
    pow_map = {}
    pow_spec = {}
    for px in range(5):
        for py in range(5 - px):
            K_pq = (ksx ** px) * (ksy ** py) * w_k
            val = np.fft.irfft2(np.conj(np.fft.rfft2(K_pq)) * chi_hat, s=(Nx_pad, Ny_pad))[:nx, :ny]
            pow_map[(px, py)] = val

    deg_list = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]
    A = np.zeros((nx, ny, m, m))
    for q, (qx, qy) in enumerate(deg_list):
        for r, (rx, ry) in enumerate(deg_list):
            A[:, :, q, r] = pow_map[(qx + rx, qy + ry)]

    A_inv = np.linalg.inv(A.reshape(N, m, m))
    b_lap = np.array([0.0, 0.0, 0.0, 2.0 / (delta ** 2), 0.0, 2.0 / (delta ** 2)])
    a_coeff = (A_inv @ b_lap).reshape(nx, ny, m)
    t_setup = time.perf_counter() - t0

    u_pad = np.zeros((Nx_pad, Ny_pad))

    def matvec_fft(u_flat):
        u_pad.fill(0.0)
        u_pad[:nx, :ny] = u_flat.reshape(nx, ny)
        u_hat = np.fft.rfft2(u_pad)
        # Batched irfft2 over all m=6 moments at once
        moms = np.fft.irfft2(K_mom_conj * u_hat[None, :, :], s=(Nx_pad, Ny_pad))[:, :nx, :ny]
        # Contract a_coeff (nx, ny, m) with moms (m, nx, ny)
        return np.einsum("ijq,qij->ij", a_coeff, moms).ravel()

    mem_bytes = K_mom_conj.nbytes + a_coeff.nbytes + u_pad.nbytes
    return matvec_fft, t_setup, mem_bytes, (Nx_pad, Ny_pad)


def time_fn(fn, arg, repeats=15):
    # Warmup
    out = fn(arg)
    t0 = time.perf_counter()
    for _ in range(repeats):
        out = fn(arg)
    return (time.perf_counter() - t0) / repeats, out


def run_benchmark_a():
    print("=== Benchmark A: 2D Grid 128x128 (N=16,384, m=6), sweeping horizon ratio delta/dx ===")
    nx, ny = 128, 128
    dx = 1.0 / (nx - 1)
    rng = np.random.default_rng(42)
    u = rng.standard_normal(nx * ny)

    header = (f"{'d/dx':>4} | {'M_nbr':>5} | {'Setup Dir':>9} | {'Setup FFT':>9} | {'Setup x':>7} | "
              f"{'MV Dir':>8} | {'MV FFT':>8} | {'MV x':>6} | {'Mem Dir':>8} | {'Mem FFT':>8} | {'Err':>8}")
    print(header)
    print("-" * len(header))

    for ratio in [3, 5, 8, 12, 16]:
        delta = (ratio + 0.01) * dx
        K_csr, t_set_d, mem_d, M_nbr = build_2d_direct_csr(nx, ny, dx, delta)
        mv_fft, t_set_f, mem_f, _ = build_2d_fft(nx, ny, dx, delta)

        t_mv_d, y_d = time_fn(K_csr.dot, u, repeats=20)
        t_mv_f, y_f = time_fn(mv_fft, u, repeats=20)
        rel_err = np.max(np.abs(y_f - y_d)) / np.max(np.abs(y_d))

        print(f"{ratio:>4} | {M_nbr:>5} | {t_set_d*1000:>7.1f}ms | {t_set_f*1000:>7.1f}ms | {t_set_d/t_set_f:>6.2f}x | "
              f"{t_mv_d*1000:>6.2f}ms | {t_mv_f*1000:>6.2f}ms | {t_mv_d/t_mv_f:>5.2f}x | "
              f"{mem_d/1e6:>6.1f}MB | {mem_f/1e6:>6.1f}MB | {rel_err:>8.1e}")


def run_benchmark_b():
    print("\n=== Benchmark B: 2D Grid Scaling at delta/dx = 10 (M_nbr=317, m=6), 100 explicit steps ===")
    header = (f"{'Grid':>7} | {'N':>6} | {'Setup Dir':>9} | {'Setup FFT':>9} | "
              f"{'100-step Dir':>12} | {'100-step FFT':>12} | {'Total x':>7} | {'Mem Dir':>8} | {'Mem FFT':>8}")
    print(header)
    print("-" * len(header))
    rng = np.random.default_rng(7)
    for n in [64, 128, 256]:
        dx = 1.0 / (n - 1)
        delta = 10.01 * dx
        u = rng.standard_normal(n * n)
        K_csr, t_set_d, mem_d, _ = build_2d_direct_csr(n, n, dx, delta)
        mv_fft, t_set_f, mem_f, _ = build_2d_fft(n, n, dx, delta)
        t_mv_d, _ = time_fn(K_csr.dot, u, repeats=10)
        t_mv_f, _ = time_fn(mv_fft, u, repeats=10)
        tot_d = t_set_d + 100 * t_mv_d
        tot_f = t_set_f + 100 * t_mv_f
        print(f"{n:>3}x{n:<3} | {n*n:>6} | {t_set_d*1000:>7.1f}ms | {t_set_f*1000:>7.1f}ms | "
              f"{tot_d*1000:>10.1f}ms | {tot_f*1000:>10.1f}ms | {tot_d/tot_f:>6.2f}x | "
              f"{mem_d/1e6:>6.1f}MB | {mem_f/1e6:>6.1f}MB")


# ---------------------------------------------------------------------------
# 1D Benchmark (N = 8192, 4th-order m=5)
# ---------------------------------------------------------------------------

def build_1d_direct_csr(N, dx, delta, order=4):
    t0 = time.perf_counter()
    m = order + 1
    M_half = int(math.floor(delta / dx + 1e-12))
    offs = []
    for ox in range(-M_half, M_half + 1):
        xi = ox * dx
        w = math.exp(-4.0 * (xi / delta) ** 2) * dx
        p = np.array([(xi / delta) ** q for q in range(m)])
        offs.append((ox, w, p))
    M_nbr = len(offs)

    A = np.zeros((N, m, m))
    for ox, w, p in offs:
        pp = np.outer(p, p) * w
        i0, i1 = max(0, -ox), min(N, N - ox)
        A[i0:i1] += pp
    A_inv = np.linalg.inv(A)
    b = np.zeros(m)
    b[order] = math.factorial(order) / (delta ** order)
    a_coeff = A_inv @ b

    rows_l, cols_l, vals_l = [], [], []
    ids = np.arange(N, dtype=np.int32)
    for ox, w, p in offs:
        i0, i1 = max(0, -ox), min(N, N - ox)
        rows_l.append(ids[i0:i1])
        cols_l.append(ids[i0 + ox:i1 + ox])
        vals_l.append((a_coeff[i0:i1] @ p) * w)
    K_csr = csr_matrix((np.concatenate(vals_l), (np.concatenate(rows_l), np.concatenate(cols_l))), shape=(N, N))
    t_setup = time.perf_counter() - t0
    mem = K_csr.data.nbytes + K_csr.indices.nbytes + K_csr.indptr.nbytes
    return K_csr, t_setup, mem, M_nbr


def build_1d_fft_fast(N, dx, delta, order=4):
    t0 = time.perf_counter()
    m = order + 1
    M_half = int(math.floor(delta / dx + 1e-12))
    N_pad = next_pow2(N + 2 * M_half)

    chi = np.zeros(N_pad)
    chi[:N] = 1.0
    chi_hat = np.fft.rfft(chi)

    offs = np.arange(N_pad)
    signed = np.where(offs <= N_pad // 2, offs, offs - N_pad)
    xi = signed * dx
    w_k = np.where(np.abs(xi) <= delta + 1e-12, np.exp(-4.0 * (xi / delta) ** 2) * dx, 0.0)
    K_all = np.stack([((xi / delta) ** s) * w_k for s in range(2 * m - 1)], axis=0)
    K_conj = np.conj(np.fft.rfft(K_all, axis=1))
    hankel = np.fft.irfft(K_conj * chi_hat[None, :], n=N_pad, axis=1)[:, :N]

    A = np.zeros((N, m, m))
    for q in range(m):
        for r in range(m):
            A[:, q, r] = hankel[q + r]
    A_inv = np.linalg.inv(A)
    b = np.zeros(m)
    b[order] = math.factorial(order) / (delta ** order)
    a_coeff = A_inv @ b
    K_mom_conj = K_conj[:m].copy()
    t_setup = time.perf_counter() - t0

    u_pad = np.zeros(N_pad)

    def matvec_fft(u):
        u_pad.fill(0.0)
        u_pad[:N] = u
        u_hat = np.fft.rfft(u_pad)
        moms = np.fft.irfft(K_mom_conj * u_hat[None, :], n=N_pad, axis=1)[:, :N]
        return np.einsum("iq,qi->i", a_coeff, moms)

    mem = K_mom_conj.nbytes + a_coeff.nbytes + u_pad.nbytes
    return matvec_fft, t_setup, mem


def run_benchmark_c():
    print("\n=== Benchmark C: 1D Grid N=8,192 (4th-order, m=5), sweeping horizon ratio delta/dx ===")
    N = 8192
    dx = 1.0 / (N - 1)
    rng = np.random.default_rng(123)
    u = rng.standard_normal(N)
    header = (f"{'d/dx':>4} | {'M_nbr':>5} | {'Setup Dir':>9} | {'Setup FFT':>9} | {'Setup x':>7} | "
              f"{'MV Dir':>8} | {'MV FFT':>8} | {'MV x':>6} | {'Mem Dir':>8} | {'Mem FFT':>8}")
    print(header)
    print("-" * len(header))
    for ratio in [4, 10, 25, 50]:
        delta = (ratio + 0.01) * dx
        K_csr, t_set_d, mem_d, M_nbr = build_1d_direct_csr(N, dx, delta, order=4)
        mv_fft, t_set_f, mem_f = build_1d_fft_fast(N, dx, delta, order=4)
        t_mv_d, _ = time_fn(K_csr.dot, u, repeats=50)
        t_mv_f, _ = time_fn(mv_fft, u, repeats=50)
        print(f"{ratio:>4} | {M_nbr:>5} | {t_set_d*1000:>7.1f}ms | {t_set_f*1000:>7.1f}ms | {t_set_d/t_set_f:>6.2f}x | "
              f"{t_mv_d*1000:>6.3f}ms | {t_mv_f*1000:>6.3f}ms | {t_mv_d/t_mv_f:>5.2f}x | "
              f"{mem_d/1e6:>6.2f}MB | {mem_f/1e6:>6.2f}MB")


if __name__ == "__main__":
    run_benchmark_a()
    run_benchmark_b()
    run_benchmark_c()
