import PeriLean.FFTPDDO.PDE
import PeriLean.FFTPDDO.Stability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field

/-!
# Consistency + Stability ⇒ Convergence for PDDO / FFT-PDDO PDE Solutions
(相容性 + 稳定性 ⇒ 收敛性：Lax 型收敛定理)

This module proves Lax-type convergence theorems for discrete PDDO PDE solutions on the
uniform periodic background grid `ZMod n`, and transfers every result to FFT-PDDO through
the exact equivalence theorems of `PeriLean.FFTPDDO.PDE`.

Throughout, `uex` denotes the exact (continuum) solution sampled at the grid nodes and `U` the
discrete PDDO solution. Consistency is the local truncation error of `uex` in the discrete
equations; stability is a discrete a-priori bound for the linear PDDO operator. Both are explicit
hypotheses with explicit constants, so the error bounds are fully quantitative.

## Main results

- `pddoOperator_consistency`, `pddoOperator_consistency_horizon`, `pddoOperator_consistency_rate`,
  `pddoOperator_consistency_grid_rate`: local consistency of a PDDO derivative from polynomial
  reproduction plus a Taylor remainder supported in the horizon,
  `|D^b f(x_i) - cᵀ b| ≤ ‖g^b‖₁ · M δ^N ≤ C_g M δ^{N - p}` (and `O(Δx^{N-p})` for `δ = κ Δx`).
- `stationaryBVP_error_le`, `stationaryBVP_error_rate`: for a stationary BVP, a stable discrete
  operator and truncation error `ε = C_δ δ^a + C_x Δx^b` give
  `|uex i - U i| ≤ C_stab (C_δ δ^a + C_x Δx^b)` at every node.
- `stationaryBVP_converges`: along any refinement sequence `δ_k, Δx_k → 0` with uniform constants,
  the nodal error tends to zero uniformly.
- `discrete_gronwall_sup`, `discrete_gronwall_sup_exp`: discrete Gronwall bound
  `|e_t| ≤ (1 + Δt K)^t (e₀ + t Δt ε) ≤ exp(K T) (e₀ + T ε)`.
- `explicitEuler_error_le`, `explicitEuler_error_rate`: convergence of explicit 1-step time
  marching under `(1 + Δt K)`-stability.
- `explicitEuler_stable_of_pdNorm`: such a stability constant from the PD-function `ℓ¹`-norms.
- `thetaMethod_error_le`, `thetaMethod_error_rate`: convergence of the implicit θ-method.
- `stationaryBVP_fft_error_rate`, `stationaryBVP_fft_converges`, `explicitEuler_fft_error_rate`,
  `explicitEuler_fft_converges`, `thetaMethod_fft_error_rate`, `thetaMethod_fft_converges`:
  the same bounds, and uniform convergence on `[0, T]` under refinement, for FFT-PDDO solutions.
-/

namespace PeriLean
namespace FFTPDDO

open Filter Topology

/-! ### Linearity of the discrete operators -/

theorem pddoOperator_sub {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f g : ι → ℝ) :
    pddoOperator sys i cert b (fun j => f j - g j) =
      pddoOperator sys i cert b f - pddoOperator sys i cert b g := by
  unfold pddoOperator
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem LinearPDEOperator.evalDirect_sub {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u w : ZMod n → ℝ) (i : ZMod n) :
    op.evalDirect gsys certs (fun j => u j - w j) i =
      op.evalDirect gsys certs u i - op.evalDirect gsys certs w i := by
  unfold LinearPDEOperator.evalDirect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pddoOperator_sub]
  ring

/-! ### Local consistency from polynomial reproduction -/

theorem pdFunction_eq_zero_of_weight_eq_zero
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (j : ι)
    (hw : sys.weight i j = 0) :
    pdFunction sys i cert b j = 0 := by
  unfold pdFunction
  rw [hw, mul_zero]

/-- **Local Consistency from Polynomial Reproduction (多项式重构 ⇒ 局部相容性)**:
If `f(x_j) = ∑_r c_r P_r(ξ_{ij}) + R_j` and the remainder satisfies `|R_j| ≤ ε` on every bond in
the support of the weight, then `|D^b f(x_i) - cᵀ b| ≤ ‖g^b‖₁ · ε`. -/
theorem pddoOperator_consistency
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (f : ι → ℝ) (c : Fin m → ℝ) (R : ι → ℝ) (ε : ℝ)
    (hdecomp : ∀ j, f j = ∑ r : Fin m, c r * sys.basis r (bond sys i j) + R j)
    (hR : ∀ j, sys.weight i j ≠ 0 → |R j| ≤ ε) :
    |pddoOperator sys i cert b f - dotProduct c b| ≤ pdFunctionL1Norm sys i cert b * ε := by
  have hf : f = fun j => (∑ r : Fin m, c r * sys.basis r (bond sys i j)) + R j := funext hdecomp
  have hsplit : pddoOperator sys i cert b f = dotProduct c b + pddoOperator sys i cert b R := by
    rw [hf, pddoOperator_add sys i cert b
      (fun j => ∑ r : Fin m, c r * sys.basis r (bond sys i j)) R,
      pddoOperator_reproduces_basis]
  rw [hsplit, add_sub_cancel_left]
  unfold pddoOperator pdFunctionL1Norm
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sys.vol_nonneg j)]
  by_cases hw : sys.weight i j = 0
  · rw [pdFunction_eq_zero_of_weight_eq_zero sys i cert b j hw]
    simp
  · calc
      |R j| * |pdFunction sys i cert b j| * sys.vol j
          = (|pdFunction sys i cert b j| * sys.vol j) * |R j| := by ring
      _ ≤ (|pdFunction sys i cert b j| * sys.vol j) * ε :=
          mul_le_mul_of_nonneg_left (hR j hw) (mul_nonneg (abs_nonneg _) (sys.vol_nonneg j))

/-- **Horizon Taylor Consistency (horizon 内 Taylor 余项相容性)**:
If the Taylor remainder satisfies `|R_j| ≤ M ‖ξ_{ij}‖^N` and the weight is supported in the
horizon `‖ξ_{ij}‖ ≤ δ`, then `|D^b f(x_i) - cᵀ b| ≤ ‖g^b‖₁ · M δ^N`. -/
theorem pddoOperator_consistency_horizon
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (f : ι → ℝ) (c : Fin m → ℝ) (R : ι → ℝ) (M δ : ℝ) (N : ℕ) (hM : 0 ≤ M)
    (hdecomp : ∀ j, f j = ∑ r : Fin m, c r * sys.basis r (bond sys i j) + R j)
    (hR : ∀ j, |R j| ≤ M * ‖bond sys i j‖ ^ N)
    (hhorizon : ∀ j, sys.weight i j ≠ 0 → ‖bond sys i j‖ ≤ δ) :
    |pddoOperator sys i cert b f - dotProduct c b| ≤
      pdFunctionL1Norm sys i cert b * (M * δ ^ N) := by
  refine pddoOperator_consistency sys i cert b f c R (M * δ ^ N) hdecomp fun j hw => ?_
  refine (hR j).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hhorizon j hw) N) hM

/-- **Consistency Rate `O(δ^{N-p})` (相容阶)**:
If additionally the PD function of a `p`-th order derivative scales as `‖g^b‖₁ δ^p ≤ C_g`,
then `|D^b f(x_i) - cᵀ b| ≤ C_g M δ^{N - p}` for `p ≤ N`. -/
theorem pddoOperator_consistency_rate
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (f : ι → ℝ) (c : Fin m → ℝ) (R : ι → ℝ) (M δ Cg : ℝ) (N p : ℕ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hpN : p ≤ N)
    (hscale : pdFunctionL1Norm sys i cert b * δ ^ p ≤ Cg)
    (hdecomp : ∀ j, f j = ∑ r : Fin m, c r * sys.basis r (bond sys i j) + R j)
    (hR : ∀ j, |R j| ≤ M * ‖bond sys i j‖ ^ N)
    (hhorizon : ∀ j, sys.weight i j ≠ 0 → ‖bond sys i j‖ ≤ δ) :
    |pddoOperator sys i cert b f - dotProduct c b| ≤ Cg * M * δ ^ (N - p) := by
  refine (pddoOperator_consistency_horizon sys i cert b f c R M δ N hM hdecomp hR hhorizon).trans ?_
  have hpow : δ ^ N = δ ^ p * δ ^ (N - p) := by
    rw [← pow_add, Nat.add_sub_cancel' hpN]
  have hnn : 0 ≤ M * δ ^ (N - p) := mul_nonneg hM (pow_nonneg hδ _)
  calc
    pdFunctionL1Norm sys i cert b * (M * δ ^ N)
        = (pdFunctionL1Norm sys i cert b * δ ^ p) * (M * δ ^ (N - p)) := by rw [hpow]; ring
    _ ≤ Cg * (M * δ ^ (N - p)) := mul_le_mul_of_nonneg_right hscale hnn
    _ = Cg * M * δ ^ (N - p) := by ring

/-- **Grid-Spacing Consistency Rate `O(Δx^{N-p})` for fixed horizon ratio `δ = κ Δx`**:
When the horizon scales proportionally with grid spacing (`δ = κ Δx`, `κ ≥ 0`, `Δx ≥ 0`),
the local truncation error scales as `O(Δx^{N - p})`. -/
theorem pddoOperator_consistency_grid_rate
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (f : ι → ℝ) (c : Fin m → ℝ) (R : ι → ℝ) (M κ Δx Cg : ℝ) (N p : ℕ)
    (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hΔx : 0 ≤ Δx) (hpN : p ≤ N)
    (hscale : pdFunctionL1Norm sys i cert b * (κ * Δx) ^ p ≤ Cg)
    (hdecomp : ∀ j, f j = ∑ r : Fin m, c r * sys.basis r (bond sys i j) + R j)
    (hR : ∀ j, |R j| ≤ M * ‖bond sys i j‖ ^ N)
    (hhorizon : ∀ j, sys.weight i j ≠ 0 → ‖bond sys i j‖ ≤ κ * Δx) :
    |pddoOperator sys i cert b f - dotProduct c b| ≤
      Cg * M * κ ^ (N - p) * Δx ^ (N - p) := by
  have h := pddoOperator_consistency_rate sys i cert b f c R M (κ * Δx) Cg N p
    hM (mul_nonneg hκ hΔx) hpN hscale hdecomp hR hhorizon
  simpa [mul_pow, mul_assoc] using h

/-! ### Stationary boundary-value problems -/

/-- Discrete stability (well-posedness) of a stationary PDDO BVP with constant `C_stab`:
residuals bounded by `r` on interior and boundary nodes force `|v i| ≤ C_stab · r`. -/
def StationaryBVP.DirectStable {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (Cstab : ℝ) : Prop :=
  ∀ (v : ZMod n → ℝ) (r : ℝ),
    (∀ i, bvp.isInterior i → |bvp.interiorOp.evalDirect gsys certs v i| ≤ r) →
    (∀ i, bvp.isBoundary i → |bvp.boundaryOp.evalDirect gsys certs v i| ≤ r) →
    ∀ i, |v i| ≤ Cstab * r

/-- **Stationary Lax Convergence (定常问题：相容 + 稳定 ⇒ 收敛)**:
If `U` solves the discrete BVP, the sampled exact solution `uex` has truncation error at most `ε`
in both interior and boundary equations, and the discrete operator is stable with constant
`C_stab`, then `|uex i - U i| ≤ C_stab · ε` at every node. -/
theorem stationaryBVP_error_le {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (Cstab ε : ℝ) (hstab : bvp.DirectStable gsys certs Cstab)
    (U uex : ZMod n → ℝ) (hU : bvp.SolvesDirect gsys certs U)
    (hint : ∀ i, bvp.isInterior i →
      |bvp.interiorOp.evalDirect gsys certs uex i - bvp.rhs i| ≤ ε)
    (hbc : ∀ i, bvp.isBoundary i →
      |bvp.boundaryOp.evalDirect gsys certs uex i - bvp.bcRhs i| ≤ ε) :
    ∀ i, |uex i - U i| ≤ Cstab * ε := by
  refine hstab (fun j => uex j - U j) ε (fun i hi => ?_) (fun i hi => ?_)
  · rw [LinearPDEOperator.evalDirect_sub, hU.1 i hi]
    exact hint i hi
  · rw [LinearPDEOperator.evalDirect_sub, hU.2 i hi]
    exact hbc i hi

/-- **Stationary Error Bound in `δ` and `Δx`**:
truncation error `C_δ δ^a + C_x Δx^b` gives `|uex i - U i| ≤ C_stab (C_δ δ^a + C_x Δx^b)`. -/
theorem stationaryBVP_error_rate {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (Cstab Cδ Cx δ Δx : ℝ) (a b : ℕ) (hstab : bvp.DirectStable gsys certs Cstab)
    (U uex : ZMod n → ℝ) (hU : bvp.SolvesDirect gsys certs U)
    (hint : ∀ i, bvp.isInterior i →
      |bvp.interiorOp.evalDirect gsys certs uex i - bvp.rhs i| ≤ Cδ * δ ^ a + Cx * Δx ^ b)
    (hbc : ∀ i, bvp.isBoundary i →
      |bvp.boundaryOp.evalDirect gsys certs uex i - bvp.bcRhs i| ≤ Cδ * δ ^ a + Cx * Δx ^ b) :
    ∀ i, |uex i - U i| ≤ Cstab * (Cδ * δ ^ a + Cx * Δx ^ b) :=
  stationaryBVP_error_le bvp gsys certs Cstab _ hstab U uex hU hint hbc

theorem tendsto_rate_bound_zero {α : Type*} {l : Filter α} (δ Δx : α → ℝ)
    (C Cδ Cx : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : Tendsto δ l (𝓝 0)) (hΔx : Tendsto Δx l (𝓝 0)) :
    Tendsto (fun k => C * (Cδ * δ k ^ a + Cx * Δx k ^ b)) l (𝓝 0) := by
  have h := ((hδ.pow a).const_mul Cδ).add ((hΔx.pow b).const_mul Cx) |>.const_mul C
  simpa [zero_pow ha, zero_pow hb] using h

/-- **Stationary Convergence under Refinement (加密收敛)**:
For a refinement sequence of grids `ZMod (N k)` with `δ_k → 0`, `Δx_k → 0`, uniform stability
constant `C_stab` and uniform consistency constants `C_δ, C_x` (orders `a, b ≥ 1`), the discrete
PDDO solutions converge uniformly to the exact solution:
for every `ε > 0`, eventually `|uex_k i - U_k i| < ε` at every node `i`. -/
theorem stationaryBVP_converges {m K_int K_bc : ℕ} (N : ℕ → ℕ) [∀ k, NeZero (N k)]
    (bvp : ∀ k, StationaryBVP (N k) m K_int K_bc)
    (gsys : ∀ k, GridPDDOSystem (ZMod (N k)) m)
    (certs : ∀ k, ∀ i : ZMod (N k), ShapeMatrixCertificate (gsys k).toPDDOSystem i)
    (U uex : ∀ k, ZMod (N k) → ℝ)
    (δ Δx : ℕ → ℝ) (Cstab Cδ Cx : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : Tendsto δ atTop (𝓝 0)) (hΔx : Tendsto Δx atTop (𝓝 0))
    (hstab : ∀ k, (bvp k).DirectStable (gsys k) (certs k) Cstab)
    (hU : ∀ k, (bvp k).SolvesDirect (gsys k) (certs k) (U k))
    (hint : ∀ k i, (bvp k).isInterior i →
      |(bvp k).interiorOp.evalDirect (gsys k) (certs k) (uex k) i - (bvp k).rhs i| ≤
        Cδ * δ k ^ a + Cx * Δx k ^ b)
    (hbc : ∀ k i, (bvp k).isBoundary i →
      |(bvp k).boundaryOp.evalDirect (gsys k) (certs k) (uex k) i - (bvp k).bcRhs i| ≤
        Cδ * δ k ^ a + Cx * Δx k ^ b) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, |uex k i - U k i| < ε := by
  intro ε hε
  have hlim := tendsto_rate_bound_zero δ Δx Cstab Cδ Cx a b ha hb hδ hΔx
  filter_upwards [hlim.eventually_lt_const hε] with k hk i
  exact lt_of_le_of_lt
    (stationaryBVP_error_rate (bvp k) (gsys k) (certs k) Cstab Cδ Cx (δ k) (Δx k) a b
      (hstab k) (U k) (uex k) (hU k) (hint k) (hbc k) i) hk

/-- **FFT-PDDO Stationary Error Bound**: the bound of `stationaryBVP_error_rate` holds verbatim
for any FFT-PDDO solution of the BVP. -/
theorem stationaryBVP_fft_error_rate {n m K_int K_bc : ℕ} [NeZero n]
    (bvp : StationaryBVP n m K_int K_bc)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (Cstab Cδ Cx δ Δx : ℝ) (a b : ℕ) (hstab : bvp.DirectStable gsys certs Cstab)
    (U uex : ZMod n → ℝ) (hU : bvp.SolvesFFT gsys certs U)
    (hint : ∀ i, bvp.isInterior i →
      |bvp.interiorOp.evalFFT gsys certs uex i - bvp.rhs i| ≤ Cδ * δ ^ a + Cx * Δx ^ b)
    (hbc : ∀ i, bvp.isBoundary i →
      |bvp.boundaryOp.evalFFT gsys certs uex i - bvp.bcRhs i| ≤ Cδ * δ ^ a + Cx * Δx ^ b) :
    ∀ i, |uex i - U i| ≤ Cstab * (Cδ * δ ^ a + Cx * Δx ^ b) := by
  refine stationaryBVP_error_rate bvp gsys certs Cstab Cδ Cx δ Δx a b hstab U uex
    ((stationaryPDE_fft_iff_direct bvp gsys certs U).mp hU) (fun i hi => ?_) (fun i hi => ?_)
  · rw [← linearPDE_fft_eq_direct]
    exact hint i hi
  · rw [← linearPDE_fft_eq_direct]
    exact hbc i hi

/-- **FFT-PDDO Stationary Convergence under Refinement**. -/
theorem stationaryBVP_fft_converges {m K_int K_bc : ℕ} (N : ℕ → ℕ) [∀ k, NeZero (N k)]
    (bvp : ∀ k, StationaryBVP (N k) m K_int K_bc)
    (gsys : ∀ k, GridPDDOSystem (ZMod (N k)) m)
    (certs : ∀ k, ∀ i : ZMod (N k), ShapeMatrixCertificate (gsys k).toPDDOSystem i)
    (U uex : ∀ k, ZMod (N k) → ℝ)
    (δ Δx : ℕ → ℝ) (Cstab Cδ Cx : ℝ) (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hδ : Tendsto δ atTop (𝓝 0)) (hΔx : Tendsto Δx atTop (𝓝 0))
    (hstab : ∀ k, (bvp k).DirectStable (gsys k) (certs k) Cstab)
    (hU : ∀ k, (bvp k).SolvesFFT (gsys k) (certs k) (U k))
    (hint : ∀ k i, (bvp k).isInterior i →
      |(bvp k).interiorOp.evalFFT (gsys k) (certs k) (uex k) i - (bvp k).rhs i| ≤
        Cδ * δ k ^ a + Cx * Δx k ^ b)
    (hbc : ∀ k i, (bvp k).isBoundary i →
      |(bvp k).boundaryOp.evalFFT (gsys k) (certs k) (uex k) i - (bvp k).bcRhs i| ≤
        Cδ * δ k ^ a + Cx * Δx k ^ b) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, |uex k i - U k i| < ε := by
  refine stationaryBVP_converges N bvp gsys certs U uex δ Δx Cstab Cδ Cx a b ha hb hδ hΔx hstab
    (fun k => (stationaryPDE_fft_iff_direct (bvp k) (gsys k) (certs k) (U k)).mp (hU k))
    (fun k i hi => ?_) (fun k i hi => ?_)
  · rw [← linearPDE_fft_eq_direct]
    exact hint k i hi
  · rw [← linearPDE_fft_eq_direct]
    exact hbc k i hi

/-! ### Discrete Gronwall inequality -/

/-- **Discrete Gronwall Inequality (离散 Gronwall 不等式)**:
if `|e_0| ≤ e₀` and each step satisfies `‖e_{t+1}‖_∞ ≤ (1 + Δt K) ‖e_t‖_∞ + Δt ε`, then
`|e_t i| ≤ (1 + Δt K)^t (e₀ + t Δt ε)`. -/
theorem discrete_gronwall_sup {ι : Type*} (e : ℕ → ι → ℝ) (dt K ε e0 : ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (h0 : ∀ i, |e 0 i| ≤ e0)
    (hstep : ∀ t M, (∀ j, |e t j| ≤ M) → ∀ i, |e (t + 1) i| ≤ (1 + dt * K) * M + dt * ε) :
    ∀ t i, |e t i| ≤ (1 + dt * K) ^ t * (e0 + t * dt * ε) := by
  intro t
  induction t with
  | zero => intro i; simpa using h0 i
  | succ t ih =>
      intro i
      have hq : 1 ≤ 1 + dt * K := le_add_of_nonneg_right (mul_nonneg hdt hK)
      have hpow : 1 ≤ (1 + dt * K) ^ (t + 1) := one_le_pow₀ hq
      calc
        |e (t + 1) i| ≤ (1 + dt * K) * ((1 + dt * K) ^ t * (e0 + t * dt * ε)) + dt * ε :=
            hstep t _ ih i
        _ = (1 + dt * K) ^ (t + 1) * (e0 + t * dt * ε) + 1 * (dt * ε) := by ring
        _ ≤ (1 + dt * K) ^ (t + 1) * (e0 + t * dt * ε) + (1 + dt * K) ^ (t + 1) * (dt * ε) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hpow (mul_nonneg hdt hε))
        _ = (1 + dt * K) ^ (t + 1) * (e0 + ((t + 1 : ℕ) : ℝ) * dt * ε) := by push_cast; ring

/-- **Exponential Gronwall Bound**: on a finite time horizon `t Δt ≤ T`,
`|e_t i| ≤ exp(K T) (e₀ + T ε)`. -/
theorem discrete_gronwall_sup_exp {ι : Type*} (e : ℕ → ι → ℝ) (dt K ε e0 T : ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ K) (hε : 0 ≤ ε) (he0 : 0 ≤ e0)
    (h0 : ∀ i, |e 0 i| ≤ e0)
    (hstep : ∀ t M, (∀ j, |e t j| ≤ M) → ∀ i, |e (t + 1) i| ≤ (1 + dt * K) * M + dt * ε)
    (t : ℕ) (hT : t * dt ≤ T) (i : ι) :
    |e t i| ≤ Real.exp (K * T) * (e0 + T * ε) := by
  refine (discrete_gronwall_sup e dt K ε e0 hdt hK hε h0 hstep t i).trans ?_
  have hbase : 1 + dt * K ≤ Real.exp (dt * K) := by
    have := Real.add_one_le_exp (dt * K)
    linarith
  have hpow : (1 + dt * K) ^ t ≤ Real.exp (K * T) := by
    calc
      (1 + dt * K) ^ t ≤ Real.exp (dt * K) ^ t :=
          pow_le_pow_left₀ (by positivity) hbase t
      _ = Real.exp (t * (dt * K)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (K * T) := by
          rw [Real.exp_le_exp]
          calc
            (t : ℝ) * (dt * K) = K * (t * dt) := by ring
            _ ≤ K * T := mul_le_mul_of_nonneg_left hT hK
  have hsum : e0 + t * dt * ε ≤ e0 + T * ε := by
    have := mul_le_mul_of_nonneg_right hT hε
    linarith
  have hnn : 0 ≤ e0 + t * dt * ε := by positivity
  exact mul_le_mul hpow hsum hnn (Real.exp_pos _).le

/-! ### Explicit 1-step time marching -/

/-- `(1 + Δt K)`-stability of the explicit Euler step `v ↦ v + Δt L v` in the `ℓ^∞` norm. -/
def LinearPDEOperator.EulerStable {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt Kstab : ℝ) : Prop :=
  ∀ (v : ZMod n → ℝ) (M : ℝ), (∀ j, |v j| ≤ M) →
    ∀ i, |v i + dt * op.evalDirect gsys certs v i| ≤ (1 + dt * Kstab) * M

/-- **Explicit-Euler Stability from PD-Function `ℓ¹`-Norms**:
if `∑_k |c_k(x_i)| ‖g^{b_k}‖₁ ≤ K_stab` at every node, the explicit Euler step is
`(1 + Δt K_stab)`-stable. (This `K_stab` depends on the discretization; a uniform-in-`δ`
constant must come from a finer stability analysis.) -/
theorem explicitEuler_stable_of_pdNorm {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt Kstab : ℝ) (hdt : 0 ≤ dt)
    (hK : ∀ i, ∑ k : Fin K, |op.coeff k i| *
      pdFunctionL1Norm gsys.toPDDOSystem i (certs i) (op.target k) ≤ Kstab) :
    op.EulerStable gsys certs dt Kstab := by
  intro v M hM i
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hL : |op.evalDirect gsys certs v i| ≤ Kstab * M := by
    unfold LinearPDEOperator.evalDirect
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k : Fin K, |op.coeff k i * pddoOperator gsys.toPDDOSystem i (certs i) (op.target k) v|
          ≤ ∑ k : Fin K, |op.coeff k i| *
              (pdFunctionL1Norm gsys.toPDDOSystem i (certs i) (op.target k) * M) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (pddoOperator_abs_le _ i (certs i) (op.target k) v M hM) (abs_nonneg _)
      _ = (∑ k : Fin K, |op.coeff k i| *
              pdFunctionL1Norm gsys.toPDDOSystem i (certs i) (op.target k)) * M := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ ≤ Kstab * M := mul_le_mul_of_nonneg_right (hK i) hM0
  calc
    |v i + dt * op.evalDirect gsys certs v i|
        ≤ |v i| + |dt * op.evalDirect gsys certs v i| := abs_add_le _ _
    _ = |v i| + dt * |op.evalDirect gsys certs v i| := by rw [abs_mul, abs_of_nonneg hdt]
    _ ≤ M + dt * (Kstab * M) := add_le_add (hM i) (mul_le_mul_of_nonneg_left hL hdt)
    _ = (1 + dt * Kstab) * M := by ring

/-- **Explicit-Euler Lax Convergence (显式时间推进：相容 + 稳定 ⇒ 收敛)**:
if the sampled exact trajectory satisfies the scheme up to a truncation error `Δt τ_t` with
`|τ_t i| ≤ ε`, the step is `(1 + Δt K)`-stable and `|uex_0 - u_0| ≤ e₀`, then
`|uex_t i - U_t i| ≤ (1 + Δt K)^t (e₀ + t Δt ε)`. -/
theorem explicitEuler_error_le {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt Kstab ε e0 : ℝ) (src : ℕ → ZMod n → ℝ) (u0 : ZMod n → ℝ)
    (uex τ : ℕ → ZMod n → ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ Kstab) (hε : 0 ≤ ε)
    (hstab : op.EulerStable gsys certs dt Kstab)
    (hexact : ∀ t i, uex (t + 1) i =
      uex t i + dt * (op.evalDirect gsys certs (uex t) i + src t i) + dt * τ t i)
    (hτ : ∀ t i, |τ t i| ≤ ε) (h0 : ∀ i, |uex 0 i - u0 i| ≤ e0) :
    ∀ t i, |uex t i - explicitEulerTrajDirect op gsys certs dt src u0 t i| ≤
      (1 + dt * Kstab) ^ t * (e0 + t * dt * ε) := by
  refine discrete_gronwall_sup
    (fun t i => uex t i - explicitEulerTrajDirect op gsys certs dt src u0 t i)
    dt Kstab ε e0 hdt hK hε (fun i => by simpa [explicitEulerTrajDirect] using h0 i) ?_
  intro t M hM i
  have herr :
      uex (t + 1) i - explicitEulerTrajDirect op gsys certs dt src u0 (t + 1) i =
        ((uex t i - explicitEulerTrajDirect op gsys certs dt src u0 t i) +
          dt * op.evalDirect gsys certs
            (fun j => uex t j - explicitEulerTrajDirect op gsys certs dt src u0 t j) i) +
          dt * τ t i := by
    rw [LinearPDEOperator.evalDirect_sub, hexact]
    simp only [explicitEulerTrajDirect]
    ring
  show |uex (t + 1) i - explicitEulerTrajDirect op gsys certs dt src u0 (t + 1) i| ≤ _
  rw [herr]
  refine (abs_add_le _ _).trans (add_le_add (hstab _ M hM i) ?_)
  rw [abs_mul, abs_of_nonneg hdt]
  exact mul_le_mul_of_nonneg_left (hτ t i) hdt

/-- **Explicit-Euler Error Bound in `δ`, `Δx` on `[0, T]`**:
`|uex_t i - U_t i| ≤ exp(K T) (e₀ + T (C_δ δ^a + C_x Δx^b))` whenever `t Δt ≤ T`. -/
theorem explicitEuler_error_rate {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt Kstab e0 T Cδ Cx δ Δx : ℝ) (a b : ℕ) (src : ℕ → ZMod n → ℝ) (u0 : ZMod n → ℝ)
    (uex τ : ℕ → ZMod n → ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ Kstab) (he0 : 0 ≤ e0)
    (hrate : 0 ≤ Cδ * δ ^ a + Cx * Δx ^ b)
    (hstab : op.EulerStable gsys certs dt Kstab)
    (hexact : ∀ t i, uex (t + 1) i =
      uex t i + dt * (op.evalDirect gsys certs (uex t) i + src t i) + dt * τ t i)
    (hτ : ∀ t i, |τ t i| ≤ Cδ * δ ^ a + Cx * Δx ^ b) (h0 : ∀ i, |uex 0 i - u0 i| ≤ e0)
    (t : ℕ) (hT : t * dt ≤ T) (i : ZMod n) :
    |uex t i - explicitEulerTrajDirect op gsys certs dt src u0 t i| ≤
      Real.exp (Kstab * T) * (e0 + T * (Cδ * δ ^ a + Cx * Δx ^ b)) := by
  refine discrete_gronwall_sup_exp
    (fun t i => uex t i - explicitEulerTrajDirect op gsys certs dt src u0 t i)
    dt Kstab _ e0 T hdt hK hrate he0 (fun i => by simpa [explicitEulerTrajDirect] using h0 i)
    ?_ t hT i
  intro s M hM j
  have herr :
      uex (s + 1) j - explicitEulerTrajDirect op gsys certs dt src u0 (s + 1) j =
        ((uex s j - explicitEulerTrajDirect op gsys certs dt src u0 s j) +
          dt * op.evalDirect gsys certs
            (fun l => uex s l - explicitEulerTrajDirect op gsys certs dt src u0 s l) j) +
          dt * τ s j := by
    rw [LinearPDEOperator.evalDirect_sub, hexact]
    simp only [explicitEulerTrajDirect]
    ring
  show |uex (s + 1) j - explicitEulerTrajDirect op gsys certs dt src u0 (s + 1) j| ≤ _
  rw [herr]
  refine (abs_add_le _ _).trans (add_le_add (hstab _ M hM j) ?_)
  rw [abs_mul, abs_of_nonneg hdt]
  exact mul_le_mul_of_nonneg_left (hτ s j) hdt

/-- **FFT-PDDO Explicit-Euler Error Bound**: identical bound for the FFT-PDDO trajectory. -/
theorem explicitEuler_fft_error_rate {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt Kstab e0 T Cδ Cx δ Δx : ℝ) (a b : ℕ) (src : ℕ → ZMod n → ℝ) (u0 : ZMod n → ℝ)
    (uex τ : ℕ → ZMod n → ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ Kstab) (he0 : 0 ≤ e0)
    (hrate : 0 ≤ Cδ * δ ^ a + Cx * Δx ^ b)
    (hstab : op.EulerStable gsys certs dt Kstab)
    (hexact : ∀ t i, uex (t + 1) i =
      uex t i + dt * (op.evalFFT gsys certs (uex t) i + src t i) + dt * τ t i)
    (hτ : ∀ t i, |τ t i| ≤ Cδ * δ ^ a + Cx * Δx ^ b) (h0 : ∀ i, |uex 0 i - u0 i| ≤ e0)
    (t : ℕ) (hT : t * dt ≤ T) (i : ZMod n) :
    |uex t i - explicitEulerTrajFFT op gsys certs dt src u0 t i| ≤
      Real.exp (Kstab * T) * (e0 + T * (Cδ * δ ^ a + Cx * Δx ^ b)) := by
  rw [explicitEulerTraj_fft_eq_direct]
  refine explicitEuler_error_rate op gsys certs dt Kstab e0 T Cδ Cx δ Δx a b src u0 uex τ
    hdt hK he0 hrate hstab (fun s j => ?_) hτ h0 t hT i
  rw [hexact, linearPDE_fft_eq_direct]

/-- **FFT-PDDO Explicit-Euler Convergence under Refinement on `[0, T]`**:
For a refinement sequence with `δ_k, Δx_k, e0_k → 0` and uniform stability/consistency constants,
the FFT-PDDO explicit Euler solution converges uniformly to the exact trajectory on `[0, T]`. -/
theorem explicitEuler_fft_converges {m K : ℕ} (N : ℕ → ℕ) [∀ k, NeZero (N k)]
    (op : ∀ k, LinearPDEOperator (N k) m K)
    (gsys : ∀ k, GridPDDOSystem (ZMod (N k)) m)
    (certs : ∀ k, ∀ i : ZMod (N k), ShapeMatrixCertificate (gsys k).toPDDOSystem i)
    (dt e0 δ Δx : ℕ → ℝ) (Kstab T Cδ Cx : ℝ) (a b : ℕ)
    (src : ∀ k, ℕ → ZMod (N k) → ℝ) (u0 : ∀ k, ZMod (N k) → ℝ)
    (uex τ : ∀ k, ℕ → ZMod (N k) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hK : 0 ≤ Kstab)
    (hdt : ∀ k, 0 ≤ dt k) (he0_nn : ∀ k, 0 ≤ e0 k)
    (hrate : ∀ k, 0 ≤ Cδ * δ k ^ a + Cx * Δx k ^ b)
    (hδ : Tendsto δ atTop (𝓝 0)) (hΔx : Tendsto Δx atTop (𝓝 0)) (he0 : Tendsto e0 atTop (𝓝 0))
    (hstab : ∀ k, (op k).EulerStable (gsys k) (certs k) (dt k) Kstab)
    (hexact : ∀ k t i, uex k (t + 1) i =
      uex k t i + dt k * ((op k).evalFFT (gsys k) (certs k) (uex k t) i + src k t i) +
        dt k * τ k t i)
    (hτ : ∀ k t i, |τ k t i| ≤ Cδ * δ k ^ a + Cx * Δx k ^ b)
    (h0 : ∀ k i, |uex k 0 i - u0 k i| ≤ e0 k) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : ℕ, t * dt k ≤ T →
      ∀ i, |uex k t i - explicitEulerTrajFFT (op k) (gsys k) (certs k) (dt k) (src k) (u0 k) t i| < ε := by
  intro ε hε
  have hlim_rate := tendsto_rate_bound_zero δ Δx T Cδ Cx a b ha hb hδ hΔx
  have hlim : Tendsto
      (fun k => Real.exp (Kstab * T) * (e0 k + T * (Cδ * δ k ^ a + Cx * Δx k ^ b)))
      atTop (𝓝 0) := by
    simpa using (he0.add hlim_rate).const_mul (Real.exp (Kstab * T))
  filter_upwards [hlim.eventually_lt_const hε] with k hk t hT i
  exact lt_of_le_of_lt
    (explicitEuler_fft_error_rate (op k) (gsys k) (certs k) (dt k) Kstab (e0 k) T Cδ Cx
      (δ k) (Δx k) a b (src k) (u0 k) (uex k) (τ k)
      (hdt k) hK (he0_nn k) (hrate k) (hstab k) (hexact k) (hτ k) (h0 k) t hT i) hk

/-! ### Implicit θ-method -/

/-- Stability of the implicit θ-step: if
`v - θ Δt L v = w + (1 - θ) Δt L w + Δt r` with `‖w‖_∞ ≤ M` and `‖r‖_∞ ≤ ε`, then
`‖v‖_∞ ≤ (1 + Δt K) M + Δt C_res ε`. -/
def LinearPDEOperator.ThetaStable {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt Kstab Cres : ℝ) : Prop :=
  ∀ (v w r : ZMod n → ℝ) (M ε : ℝ),
    (∀ i, v i - theta * dt * op.evalDirect gsys certs v i =
      w i + (1 - theta) * dt * op.evalDirect gsys certs w i + dt * r i) →
    (∀ j, |w j| ≤ M) → (∀ j, |r j| ≤ ε) →
    ∀ i, |v i| ≤ (1 + dt * Kstab) * M + dt * (Cres * ε)

/-- **Implicit θ-Method Lax Convergence (隐式 θ 格式：相容 + 稳定 ⇒ 收敛)**:
`|uex_t i - U_t i| ≤ (1 + Δt K)^t (e₀ + t Δt C_res ε)`. -/
theorem thetaMethod_error_le {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt Kstab Cres ε e0 : ℝ) (src U uex τ : ℕ → ZMod n → ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ Kstab) (hCres : 0 ≤ Cres) (hε : 0 ≤ ε)
    (hstab : op.ThetaStable gsys certs theta dt Kstab Cres)
    (hU : ∀ t, SatisfiesThetaStepDirect op gsys certs theta dt (src t) (U t) (U (t + 1)))
    (hexact : ∀ t i, uex (t + 1) i - theta * dt * op.evalDirect gsys certs (uex (t + 1)) i =
      uex t i + (1 - theta) * dt * op.evalDirect gsys certs (uex t) i + dt * src t i +
        dt * τ t i)
    (hτ : ∀ t i, |τ t i| ≤ ε) (h0 : ∀ i, |uex 0 i - U 0 i| ≤ e0) :
    ∀ t i, |uex t i - U t i| ≤ (1 + dt * Kstab) ^ t * (e0 + t * dt * (Cres * ε)) := by
  refine discrete_gronwall_sup (fun t i => uex t i - U t i) dt Kstab (Cres * ε) e0
    hdt hK (mul_nonneg hCres hε) h0 ?_
  intro t M hM i
  refine hstab (fun j => uex (t + 1) j - U (t + 1) j) (fun j => uex t j - U t j) (τ t) M ε
    (fun j => ?_) hM (hτ t) i
  rw [LinearPDEOperator.evalDirect_sub, LinearPDEOperator.evalDirect_sub]
  linear_combination hexact t j - hU t j

/-- **θ-Method Error Bound in `δ`, `Δx` on `[0, T]`**:
`|uex_t i - U_t i| ≤ exp(K T) (e₀ + T C_res (C_δ δ^a + C_x Δx^b))` whenever `t Δt ≤ T`. -/
theorem thetaMethod_error_rate {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt Kstab Cres e0 T Cδ Cx δ Δx : ℝ) (a b : ℕ) (src U uex τ : ℕ → ZMod n → ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ Kstab) (hCres : 0 ≤ Cres) (he0 : 0 ≤ e0)
    (hrate : 0 ≤ Cδ * δ ^ a + Cx * Δx ^ b)
    (hstab : op.ThetaStable gsys certs theta dt Kstab Cres)
    (hU : ∀ t, SatisfiesThetaStepDirect op gsys certs theta dt (src t) (U t) (U (t + 1)))
    (hexact : ∀ t i, uex (t + 1) i - theta * dt * op.evalDirect gsys certs (uex (t + 1)) i =
      uex t i + (1 - theta) * dt * op.evalDirect gsys certs (uex t) i + dt * src t i +
        dt * τ t i)
    (hτ : ∀ t i, |τ t i| ≤ Cδ * δ ^ a + Cx * Δx ^ b) (h0 : ∀ i, |uex 0 i - U 0 i| ≤ e0)
    (t : ℕ) (hT : t * dt ≤ T) (i : ZMod n) :
    |uex t i - U t i| ≤
      Real.exp (Kstab * T) * (e0 + T * (Cres * (Cδ * δ ^ a + Cx * Δx ^ b))) := by
  refine discrete_gronwall_sup_exp (fun t i => uex t i - U t i) dt Kstab _ e0 T
    hdt hK (mul_nonneg hCres hrate) he0 h0 ?_ t hT i
  intro s M hM j
  refine hstab (fun l => uex (s + 1) l - U (s + 1) l) (fun l => uex s l - U s l) (τ s) M _
    (fun l => ?_) hM (hτ s) j
  rw [LinearPDEOperator.evalDirect_sub, LinearPDEOperator.evalDirect_sub]
  linear_combination hexact s l - hU s l

/-- **FFT-PDDO θ-Method Error Bound**: identical bound for FFT-PDDO θ-method solutions. -/
theorem thetaMethod_fft_error_rate {n m K : ℕ} [NeZero n]
    (op : LinearPDEOperator n m K)
    (gsys : GridPDDOSystem (ZMod n) m)
    (certs : ∀ i : ZMod n, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt Kstab Cres e0 T Cδ Cx δ Δx : ℝ) (a b : ℕ) (src U uex τ : ℕ → ZMod n → ℝ)
    (hdt : 0 ≤ dt) (hK : 0 ≤ Kstab) (hCres : 0 ≤ Cres) (he0 : 0 ≤ e0)
    (hrate : 0 ≤ Cδ * δ ^ a + Cx * Δx ^ b)
    (hstab : op.ThetaStable gsys certs theta dt Kstab Cres)
    (hU : ∀ t, SatisfiesThetaStepFFT op gsys certs theta dt (src t) (U t) (U (t + 1)))
    (hexact : ∀ t i, uex (t + 1) i - theta * dt * op.evalFFT gsys certs (uex (t + 1)) i =
      uex t i + (1 - theta) * dt * op.evalFFT gsys certs (uex t) i + dt * src t i +
        dt * τ t i)
    (hτ : ∀ t i, |τ t i| ≤ Cδ * δ ^ a + Cx * Δx ^ b) (h0 : ∀ i, |uex 0 i - U 0 i| ≤ e0)
    (t : ℕ) (hT : t * dt ≤ T) (i : ZMod n) :
    |uex t i - U t i| ≤
      Real.exp (Kstab * T) * (e0 + T * (Cres * (Cδ * δ ^ a + Cx * Δx ^ b))) := by
  refine thetaMethod_error_rate op gsys certs theta dt Kstab Cres e0 T Cδ Cx δ Δx a b src U uex τ
    hdt hK hCres he0 hrate hstab
    (fun s => (thetaStep_fft_iff_direct op gsys certs theta dt (src s) (U s) (U (s + 1))).mp (hU s))
    (fun s j => ?_) hτ h0 t hT i
  have := hexact s j
  simpa only [linearPDE_fft_eq_direct] using this

/-- **FFT-PDDO θ-Method Convergence under Refinement on `[0, T]`**:
For a refinement sequence with `δ_k, Δx_k, e0_k → 0` and uniform stability/consistency constants,
FFT-PDDO implicit θ-method solutions converge uniformly to the exact trajectory on `[0, T]`. -/
theorem thetaMethod_fft_converges {m K : ℕ} (N : ℕ → ℕ) [∀ k, NeZero (N k)]
    (op : ∀ k, LinearPDEOperator (N k) m K)
    (gsys : ∀ k, GridPDDOSystem (ZMod (N k)) m)
    (certs : ∀ k, ∀ i : ZMod (N k), ShapeMatrixCertificate (gsys k).toPDDOSystem i)
    (theta : ℝ) (dt e0 δ Δx : ℕ → ℝ) (Kstab Cres T Cδ Cx : ℝ) (a b : ℕ)
    (src U uex τ : ∀ k, ℕ → ZMod (N k) → ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hK : 0 ≤ Kstab) (hCres : 0 ≤ Cres)
    (hdt : ∀ k, 0 ≤ dt k) (he0_nn : ∀ k, 0 ≤ e0 k)
    (hrate : ∀ k, 0 ≤ Cδ * δ k ^ a + Cx * Δx k ^ b)
    (hδ : Tendsto δ atTop (𝓝 0)) (hΔx : Tendsto Δx atTop (𝓝 0)) (he0 : Tendsto e0 atTop (𝓝 0))
    (hstab : ∀ k, (op k).ThetaStable (gsys k) (certs k) theta (dt k) Kstab Cres)
    (hU : ∀ k t, SatisfiesThetaStepFFT (op k) (gsys k) (certs k) theta (dt k)
      (src k t) (U k t) (U k (t + 1)))
    (hexact : ∀ k t i,
      uex k (t + 1) i - theta * dt k * (op k).evalFFT (gsys k) (certs k) (uex k (t + 1)) i =
        uex k t i + (1 - theta) * dt k * (op k).evalFFT (gsys k) (certs k) (uex k t) i +
          dt k * src k t i + dt k * τ k t i)
    (hτ : ∀ k t i, |τ k t i| ≤ Cδ * δ k ^ a + Cx * Δx k ^ b)
    (h0 : ∀ k i, |uex k 0 i - U k 0 i| ≤ e0 k) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t : ℕ, t * dt k ≤ T →
      ∀ i, |uex k t i - U k t i| < ε := by
  intro ε hε
  have hlim_rate := tendsto_rate_bound_zero δ Δx (T * Cres) Cδ Cx a b ha hb hδ hΔx
  have hlim : Tendsto
      (fun k => Real.exp (Kstab * T) *
        (e0 k + T * (Cres * (Cδ * δ k ^ a + Cx * Δx k ^ b))))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using (he0.add hlim_rate).const_mul (Real.exp (Kstab * T))
  filter_upwards [hlim.eventually_lt_const hε] with k hk t hT i
  exact lt_of_le_of_lt
    (thetaMethod_fft_error_rate (op k) (gsys k) (certs k) theta (dt k) Kstab Cres (e0 k) T
      Cδ Cx (δ k) (Δx k) a b (src k) (U k) (uex k) (τ k)
      (hdt k) hK hCres (he0_nn k) (hrate k) (hstab k) (hU k) (hexact k) (hτ k) (h0 k) t hT i) hk

end FFTPDDO
end PeriLean
