import PeriLean.FFTPDDO.Basic
import PeriLean.FFTPDDO.Convolution
import PeriLean.FFTPDDO.FFT
import PeriLean.FFTPDDO.BrokenBonds
import PeriLean.FFTPDDO.Symbol
import PeriLean.FFTPDDO.SymbolTruncation
import PeriLean.FFTPDDO.Stability
import PeriLean.FFTPDDO.PDE
import PeriLean.FFTPDDO.TensorFFT
import PeriLean.FFTPDDO.HighOrderCFL
import PeriLean.FFTPDDO.Conditioning
import PeriLean.FFTPDDO.WoodburyPerturbation
import PeriLean.FFTPDDO.Convergence
import PeriLean.FFTPDDO.NUFFT

/-!
# FFT-PDDO (Fast Fourier Transform Peridynamic Differential Operator)

The entry point for the FFT-PDDO formal verification package:
- `PeriLean.FFTPDDO.Basic`: PDDO shape matrix, moment vector, PD functions, orthogonality,
  moment-vector factorization, and polynomial reproducibility.
- `PeriLean.FFTPDDO.Convolution`: Domain-indicator truncated-family equivalence, discrete
  correlation/convolution identities, and 1D monomial Hankel reduction.
- `PeriLean.FFTPDDO.FFT`: 1D DFT/IDFT inversion, circular convolution theorem, and exact
  zero-error equivalence between FFT-PDDO and direct-sum PDDO.
- `PeriLean.FFTPDDO.BrokenBonds`: Broken-bond additive decomposition, Sherman-Morrison
  rank-1 and Woodbury rank-`k` inverse formulas, and damaged shape-matrix certificates.
- `PeriLean.FFTPDDO.Symbol`: Plane-wave eigenfunctions, Fourier symbol Taylor consistency
  `σ_p(k) = (ik)^p + O(k^m)`, uniform spectral bound, and even/odd parity laws.
- `PeriLean.FFTPDDO.Stability`: Discrete `ℓ^∞` bound, central-difference von Neumann CFL
  criterion, Loewner monotonicity under truncation/bond breaking, and coercivity bound.
- `PeriLean.FFTPDDO.PDE`: Exact equivalence between FFT-PDDO and direct-sum PDDO for
  arbitrary-order linear PDE operators, stationary BVPs with BCs, explicit 1-step/2-step
  time-marching trajectories, and implicit θ-method steps.
- `PeriLean.FFTPDDO.TensorFFT`: 2D (`ZMod nx × ZMod ny`) and 3D (`ZMod nx × ZMod ny × ZMod nz`)
  tensor-product DFT/IDFT separability, inversion, circular convolution, exact FFT-PDDO and
  linear PDE equivalence, and multivariate monomial multi-index kernel reduction.
- `PeriLean.FFTPDDO.Convergence`: Lax-type "consistency + stability ⇒ convergence" theorems with
  explicit `(δ, Δx)` error bounds for stationary BVPs, explicit Euler and implicit θ-method
  time marching, for both direct-sum PDDO and FFT-PDDO.
- `PeriLean.FFTPDDO.NUFFT`: Non-uniform particles spread/interpolated to the background grid:
  effective-kernel identity, perturbation error identity, first-order `O(hS + hT)` and
  second-order `O((hS + hT)²)` NUFFT-PDDO error bounds, and coercivity preservation.
-/
