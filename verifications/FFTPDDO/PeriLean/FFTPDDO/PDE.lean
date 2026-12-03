import PeriLean.FFTPDDO.FFT

/-!
# FFT-PDDO vs Direct PDDO Equivalence for Arbitrary-Order PDEs

This module proves that solving arbitrary-order linear PDEs with FFT-PDDO produces the exact
same discrete operators, boundary-value solutions, explicit time-marching trajectories, and
implicit time-stepping equations as original direct-sum PDDO on a uniform periodic background
grid `ZMod n` with arbitrary domain indicator `χ`.

## Main results

- `fftPddoOperator_eq_direct`: Real-valued FFT-PDDO operator equals direct-sum PDDO.
- `linearPDE_fft_eq_direct`: Exact equality for arbitrary-order linear spatial operators
  `L u(x_i) = ∑_k c_k(x_i) D^{b_k} u(x_i)`.
- `stationaryPDE_fft_iff_direct`: A discrete field solves a stationary BVP (with arbitrary
  Dirichlet/Neumann/Robin/higher-order PDDO boundary conditions) under FFT-PDDO iff it solves
  the same BVP under direct PDDO.
- `explicitEulerTraj_fft_eq_direct`: Exact trajectory identity at every time step `t : ℕ` for
  explicit 1-step time marching (`u^{t+1} = u^t + Δt (L u^t + f^t)`).
- `centralDiffTraj_fft_eq_direct`: Exact trajectory identity at every time step `t : ℕ` for
  explicit 2-step central-difference time marching (`u^{t+1} = 2 u^t - u^{t-1} + Δt² (L u^t + f^t)`).
- `thetaStep_fft_iff_direct`: Equivalence of implicit θ-method time steps.
-/

namespace PeriLean
namespace FFTPDDO

open scoped BigOperators

/-- Real-valued FFT-PDDO derivative operator on `ZMod n`, defined as the real part of the
complex DFT/IDFT contraction `bᵀ A_i⁻¹ ℱ⁻¹(conj(ℱ(K)) · ℱ(χ f))`. -/
noncomputable def fftPddoOperator {n : ℕ} [NeZero n] {m : ℕ}
    (gsys : GridPDDOSystem (ZMod n) m) (i : ZMod n)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : ZMod n → ℝ) : ℝ :=
  (∑ q : Fin m, (b q : ℂ) * ∑ r : Fin m, (cert.invMatrix q r : ℂ) *
    idft n (fun k =>
      star (dft n (fun ξ => (momentKernel gsys r ξ : ℂ)) k) *
        dft n (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i).re

/-- The real-valued FFT-PDDO operator equals the direct-sum PDDO operator identically. -/
theorem fftPddoOperator_eq_direct {n : ℕ} [NeZero n] {m : ℕ}
    (gsys : GridPDDOSystem (ZMod n) m) (i : ZMod n)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : ZMod n → ℝ) :
    fftPddoOperator gsys i cert b f =
      pddoOperator gsys.toPDDOSystem i cert b f := by
  unfold fftPddoOperator
  rw [← fft_pddo_exact_equivalence gsys i cert b f]
  exact Complex.ofReal_re _

/-- An arbitrary-order linear PDE spatial operator with `K` derivative terms:
`L u(x_i) = ∑_{k : Fin K} coeff k i * D^{target k} u(x_i)`.
By choosing `target k : Fin m → ℝ` appropriately, this represents any linear combination of
0th, 1st, 2nd, 4th, or arbitrary-order derivatives (as well as boundary operators). -/
structure LinearPDEOperator (n m K : ℕ) where
  coeff : Fin K → ZMod n → ℝ
  target : Fin K → Fin m → ℝ

/-- Evaluate a linear PDE operator using original direct-sum PDDO. -/
def LinearPDEOperator.evalDirect {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  ∑ k : Fin K, op.coeff k i * pddoOperator gsys.toPDDOSystem i (certs i) (op.target k) u

/-- Evaluate a linear PDE operator using FFT-PDDO. -/
noncomputable def LinearPDEOperator.evalFFT {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  ∑ k : Fin K, op.coeff k i * fftPddoOperator gsys i (certs i) (op.target k) u

/-- **Arbitrary-Order Linear PDE Operator Equivalence**:
FFT-PDDO and direct PDDO produce the exact same discrete spatial operator `L u` at every node. -/
theorem linearPDE_fft_eq_direct {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) (i : ZMod n) :
    op.evalFFT gsys certs u i = op.evalDirect gsys certs u i := by
  unfold LinearPDEOperator.evalFFT LinearPDEOperator.evalDirect
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fftPddoOperator_eq_direct]

/-- Functional form of `linearPDE_fft_eq_direct`. -/
theorem linearPDE_fft_eq_direct_fun {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) :
    op.evalFFT gsys certs u = op.evalDirect gsys certs u := by
  funext i
  exact linearPDE_fft_eq_direct op gsys certs u i

/-- A stationary boundary-value problem (BVP):
- `L u = rhs` on interior nodes `isInterior`
- `B u = bcRhs` on boundary nodes `isBoundary` (Dirichlet, Neumann, Robin, or higher-order). -/
structure StationaryBVP (n m K_int K_bc : ℕ) where
  interiorOp : LinearPDEOperator n m K_int
  boundaryOp : LinearPDEOperator n m K_bc
  isInterior : ZMod n → Prop
  isBoundary : ZMod n → Prop
  rhs : ZMod n → ℝ
  bcRhs : ZMod n → ℝ

/-- Direct-PDDO discrete BVP solution predicate. -/
def StationaryBVP.SolvesDirect {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) : Prop :=
  (∀ i, bvp.isInterior i → bvp.interiorOp.evalDirect gsys certs u i = bvp.rhs i) ∧
  (∀ i, bvp.isBoundary i → bvp.boundaryOp.evalDirect gsys certs u i = bvp.bcRhs i)

/-- FFT-PDDO discrete BVP solution predicate. -/
def StationaryBVP.SolvesFFT {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) : Prop :=
  (∀ i, bvp.isInterior i → bvp.interiorOp.evalFFT gsys certs u i = bvp.rhs i) ∧
  (∀ i, bvp.isBoundary i → bvp.boundaryOp.evalFFT gsys certs u i = bvp.bcRhs i)

/-- **Stationary BVP Solution Equivalence**:
A discrete field `u` solves an arbitrary-order stationary PDE BVP under FFT-PDDO if and only if
it solves the same BVP under original direct-sum PDDO. -/
theorem stationaryPDE_fft_iff_direct {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod n → ℝ) :
    bvp.SolvesFFT gsys certs u ↔ bvp.SolvesDirect gsys certs u := by
  unfold StationaryBVP.SolvesFFT StationaryBVP.SolvesDirect
  constructor <;> rintro ⟨hInt, hBc⟩ <;> refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [← linearPDE_fft_eq_direct]
    exact hInt i hi
  · rw [← linearPDE_fft_eq_direct]
    exact hBc i hi
  · rw [linearPDE_fft_eq_direct]
    exact hInt i hi
  · rw [linearPDE_fft_eq_direct]
    exact hBc i hi

/-- Explicit 1-step forward Euler time-marching trajectory under direct PDDO:
`u^{t+1} = u^t + Δt * (L u^t + src t)`. -/
def explicitEulerTrajDirect {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → ZMod n → ℝ) (u0 : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => u0
  | t + 1 => fun i =>
      let ut := explicitEulerTrajDirect op gsys certs dt src u0 t
      ut i + dt * (op.evalDirect gsys certs ut i + src t i)

/-- Explicit 1-step forward Euler time-marching trajectory under FFT-PDDO. -/
noncomputable def explicitEulerTrajFFT {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → ZMod n → ℝ) (u0 : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => u0
  | t + 1 => fun i =>
      let ut := explicitEulerTrajFFT op gsys certs dt src u0 t
      ut i + dt * (op.evalFFT gsys certs ut i + src t i)

/-- **Explicit 1-Step PDE Trajectory Equivalence**:
For every time step `t : ℕ`, FFT-PDDO and direct PDDO generate the exact same solution field. -/
theorem explicitEulerTraj_fft_eq_direct {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → ZMod n → ℝ) (u0 : ZMod n → ℝ) (t : ℕ) :
    explicitEulerTrajFFT op gsys certs dt src u0 t =
      explicitEulerTrajDirect op gsys certs dt src u0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext i
      simp only [explicitEulerTrajFFT, explicitEulerTrajDirect, ih, linearPDE_fft_eq_direct]

/-- Explicit 2-step central-difference trajectory under direct PDDO (wave / dynamic beam PDEs):
`u^{t+2} = 2 u^{t+1} - u^t + Δt² * (L u^{t+1} + src (t + 1))`. -/
def centralDiffTrajDirect {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → ZMod n → ℝ) (u0 u1 : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => u0
  | 1 => u1
  | t + 2 => fun i =>
      let uPrev := centralDiffTrajDirect op gsys certs dt src u0 u1 t
      let uCurr := centralDiffTrajDirect op gsys certs dt src u0 u1 (t + 1)
      2 * uCurr i - uPrev i + dt ^ 2 * (op.evalDirect gsys certs uCurr i + src (t + 1) i)

/-- Explicit 2-step central-difference trajectory under FFT-PDDO. -/
noncomputable def centralDiffTrajFFT {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → ZMod n → ℝ) (u0 u1 : ZMod n → ℝ) : ℕ → ZMod n → ℝ
  | 0 => u0
  | 1 => u1
  | t + 2 => fun i =>
      let uPrev := centralDiffTrajFFT op gsys certs dt src u0 u1 t
      let uCurr := centralDiffTrajFFT op gsys certs dt src u0 u1 (t + 1)
      2 * uCurr i - uPrev i + dt ^ 2 * (op.evalFFT gsys certs uCurr i + src (t + 1) i)

/-- **Explicit 2-Step PDE Trajectory Equivalence**:
For every time step `t : ℕ`, FFT-PDDO and direct PDDO generate the exact same wave/dynamic field. -/
theorem centralDiffTraj_fft_eq_direct {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → ZMod n → ℝ) (u0 u1 : ZMod n → ℝ) (t : ℕ) :
    centralDiffTrajFFT op gsys certs dt src u0 u1 t =
      centralDiffTrajDirect op gsys certs dt src u0 u1 t := by
  have hpair : ∀ k : ℕ,
      centralDiffTrajFFT op gsys certs dt src u0 u1 k =
        centralDiffTrajDirect op gsys certs dt src u0 u1 k ∧
      centralDiffTrajFFT op gsys certs dt src u0 u1 (k + 1) =
        centralDiffTrajDirect op gsys certs dt src u0 u1 (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        funext i
        simp only [centralDiffTrajFFT, centralDiffTrajDirect, ih.1, ih.2, linearPDE_fft_eq_direct]
  exact (hpair t).1

/-- Implicit θ-method step equation under direct PDDO:
`u_next i - θ * Δt * L u_next i = u_curr i + (1 - θ) * Δt * L u_curr i + Δt * src i`. -/
def SatisfiesThetaStepDirect {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt : ℝ) (src u_curr u_next : ZMod n → ℝ) : Prop :=
  ∀ i : ZMod n,
    u_next i - theta * dt * op.evalDirect gsys certs u_next i =
      u_curr i + (1 - theta) * dt * op.evalDirect gsys certs u_curr i + dt * src i

/-- Implicit θ-method step equation under FFT-PDDO. -/
def SatisfiesThetaStepFFT {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt : ℝ) (src u_curr u_next : ZMod n → ℝ) : Prop :=
  ∀ i : ZMod n,
    u_next i - theta * dt * op.evalFFT gsys certs u_next i =
      u_curr i + (1 - theta) * dt * op.evalFFT gsys certs u_curr i + dt * src i

/-- **Implicit θ-Method Equivalence**:
An implicit time step (backward Euler `θ = 1`, Crank-Nicolson `θ = 1/2`, etc.) has the exact
same solution set under FFT-PDDO and direct PDDO. -/
theorem thetaStep_fft_iff_direct {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt : ℝ) (src u_curr u_next : ZMod n → ℝ) :
    SatisfiesThetaStepFFT op gsys certs theta dt src u_curr u_next ↔
      SatisfiesThetaStepDirect op gsys certs theta dt src u_curr u_next := by
  unfold SatisfiesThetaStepFFT SatisfiesThetaStepDirect
  constructor <;> intro h i
  · simpa only [linearPDE_fft_eq_direct] using h i
  · simpa only [linearPDE_fft_eq_direct] using h i

end FFTPDDO
end PeriLean
