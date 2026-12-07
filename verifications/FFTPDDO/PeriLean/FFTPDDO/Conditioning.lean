import PeriLean.FFTPDDO.Stability
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Shape-Matrix Conditioning Bounds Near Boundaries and Crack Tips (边界与裂尖形状矩阵条件数界)

This module formalizes quantitative spectral and condition-number bounds for PDDO shape matrices
`A_i = ∑_j w_{ij} V_j P(ξ_{ij}) P(ξ_{ij})ᵀ`:

1. **Symmetric PSD Matrix Norm Lemmas**:
   - Generalized Cauchy-Schwarz for symmetric PSD bilinear forms (`symm_psd_cauchy_schwarz`).
   - Operator `ℓ²`-norm bound `‖M v‖₂² ≤ Λ² ‖v‖₂²` from the Rayleigh upper bound `vᵀ M v ≤ Λ ‖v‖₂²`
     (`symm_psd_mulVec_sq_norm_le`).
   - General coercivity inverse bound `λ_min² ‖A⁻¹ r‖₂² ≤ ‖r‖₂²` (`symm_coercive_inv_sq_norm_le`).
2. **Trace Upper Bound for the Shape Matrix (`shapeMatrix_trace_eq`, `shapeMatrix_quadForm_le_trace`)**:
   `vᵀ A_i v ≤ tr(A_i) ‖v‖₂²` where `tr(A_i) = ∑_j w_{ij} V_j ‖P(ξ_{ij})‖₂²`.
3. **Crack-Tip Conditioning Bound (`damaged_shapeMatrix_coercivity_lower_bound`,
   `damaged_shapeMatrix_spectralBounds`)**:
   With broken-bond energy `β = ∑_{j ∈ B_i} w_{ij} V_j ‖P(ξ_{ij})‖₂²`,
   `λ_min(A_i^dmg) ≥ λ_min(A_i) - β` and `λ_max(A_i^dmg) ≤ λ_max(A_i)`,
   yielding the condition-number upper bound `κ(A_i^dmg) ≤ λ_max / (λ_min - β)` whenever `β < λ_min`.
4. **Boundary-Truncation Conditioning Bound (`truncated_shapeMatrix_coercivity_lower_bound`,
   `truncated_shapeMatrix_spectralBounds`)**:
   Near domain boundaries/corners (`χ₁ ≤ χ₂`), with truncation deficit
   `δ_trunc = ∑_j w(j - i) (χ₂(j) - χ₁(j)) ‖P(ξ_{ij})‖₂²`,
   `λ_min(A_i(χ₁)) ≥ λ_min(A_i(χ₂)) - δ_trunc` and `κ(A_i(χ₁)) ≤ λ_max / (λ_min - δ_trunc)`.
5. **Inverse Spectral Bounds & Relative Error Amplification**:
   - `SpectralBounds A lamMin lamMax` implies `SpectralBounds A⁻¹ (1 / lamMax) (1 / lamMin)`.
   - Relative error amplification `(‖δx‖₂ / ‖x‖₂)² ≤ (λ_max / λ_min)² (‖δm‖₂ / ‖m‖₂)²`
     (`linearSystem_relative_error_bound`, `linearSystem_relative_error_ratio_le`).
   - PDDO derivative sensitivity to moment-vector perturbation (`pddoOperator_moment_perturbation_bound`).
-/

/-! ### 1. Elementary Spectral Bounds for Symmetric PSD Matrices -/

/-- Nonnegativity of the squared Euclidean norm `dotProduct v v`. -/
theorem dotProduct_self_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun q _ => mul_self_nonneg (v q)

/-- **Cauchy-Schwarz Inequality for Symmetric PSD Bilinear Forms**:
If `Mᵀ = M` and `∀ z, 0 ≤ zᵀ M z`, then `(xᵀ M y)² ≤ (xᵀ M x)(yᵀ M y)`. -/
theorem symm_psd_cauchy_schwarz {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : Matrix.transpose M = M)
    (hpsd : ∀ z : Fin m → ℝ, 0 ≤ dotProduct z (M.mulVec z))
    (x y : Fin m → ℝ) :
    (dotProduct x (M.mulVec y)) ^ 2 ≤
      dotProduct x (M.mulVec x) * dotProduct y (M.mulVec y) := by
  have hsym : dotProduct y (M.mulVec x) = dotProduct x (M.mulVec y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]
  have hquad : ∀ t : ℝ,
      0 ≤ dotProduct x (M.mulVec x) + 2 * t * dotProduct x (M.mulVec y) +
        t ^ 2 * dotProduct y (M.mulVec y) := by
    intro t
    have h := hpsd (x + t • y)
    have hexpand : dotProduct (x + t • y) (M.mulVec (x + t • y)) =
        dotProduct x (M.mulVec x) + 2 * t * dotProduct x (M.mulVec y) +
          t ^ 2 * dotProduct y (M.mulVec y) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
      ring
    linarith
  set a := dotProduct y (M.mulVec y)
  set b := dotProduct x (M.mulVec y)
  set c := dotProduct x (M.mulVec x)
  have ha : 0 ≤ a := hpsd y
  have hc : 0 ≤ c := hpsd x
  rcases ha.eq_or_lt with ha0 | hapos
  · have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(c + 1) / (2 * b))
      rw [← ha0] at h1
      have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
        field_simp [hne]
      linarith
    rw [hb0, ← ha0]
    norm_num
  · have hmin := hquad (-b / a)
    have hmul := mul_nonneg hmin hapos.le
    have hsimp : (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) * a = a * c - b ^ 2 := by
      field_simp [hapos.ne']
      ring
    linarith

/-- **Operator `ℓ²`-Norm Bound for Symmetric PSD Matrices**:
If `Mᵀ = M`, `0 ≤ vᵀ M v ≤ Λ (v · v)` for all `v`, and `0 ≤ Λ`, then
`‖M v‖₂² ≤ Λ² ‖v‖₂²` for all `v`. -/
theorem symm_psd_mulVec_sq_norm_le {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : Matrix.transpose M = M)
    (hpsd : ∀ z : Fin m → ℝ, 0 ≤ dotProduct z (M.mulVec z))
    (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hupper : ∀ z : Fin m → ℝ, dotProduct z (M.mulVec z) ≤ Λ * dotProduct z z)
    (v : Fin m → ℝ) :
    dotProduct (M.mulVec v) (M.mulVec v) ≤ Λ ^ 2 * dotProduct v v := by
  have hsym_sq : dotProduct v (M.mulVec (M.mulVec v)) = dotProduct (M.mulVec v) (M.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]
  have hcs := symm_psd_cauchy_schwarz M hM hpsd v (M.mulVec v)
  rw [hsym_sq] at hcs
  have h1 : dotProduct v (M.mulVec v) ≤ Λ * dotProduct v v := hupper v
  have h2 : dotProduct (M.mulVec v) (M.mulVec (M.mulVec v)) ≤
      Λ * dotProduct (M.mulVec v) (M.mulVec v) := hupper (M.mulVec v)
  have hprod :
      dotProduct v (M.mulVec v) * dotProduct (M.mulVec v) (M.mulVec (M.mulVec v)) ≤
        (Λ * dotProduct v v) * (Λ * dotProduct (M.mulVec v) (M.mulVec v)) :=
    mul_le_mul h1 h2 (hpsd (M.mulVec v)) (mul_nonneg hΛ (dotProduct_self_nonneg v))
  have hcomb :
      dotProduct (M.mulVec v) (M.mulVec v) * dotProduct (M.mulVec v) (M.mulVec v) ≤
        (Λ ^ 2 * dotProduct v v) * dotProduct (M.mulVec v) (M.mulVec v) := by
    nlinarith
  have hnorm_nonneg : 0 ≤ dotProduct (M.mulVec v) (M.mulVec v) := dotProduct_self_nonneg _
  rcases hnorm_nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (sq_nonneg Λ) (dotProduct_self_nonneg v)
  · exact le_of_mul_le_mul_right hcomb hpos

/-- **General Coercivity Inverse Norm Bound**:
If `A * Ainv = 1` and `lamMin (v · v) ≤ vᵀ A v` (`lamMin > 0`), then
`lamMin² ‖Ainv rhs‖₂² ≤ ‖rhs‖₂²`. -/
theorem symm_coercive_inv_sq_norm_le {m : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ)
    (hright : A * Ainv = 1)
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (rhs : Fin m → ℝ) :
    lamMin ^ 2 * dotProduct (Ainv.mulVec rhs) (Ainv.mulVec rhs) ≤ dotProduct rhs rhs := by
  set x := Ainv.mulVec rhs
  have hAx : A.mulVec x = rhs := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have h1 : lamMin * dotProduct x x ≤ dotProduct x rhs := by
    have := hcoerc x
    rwa [hAx] at this
  have hxx : 0 ≤ dotProduct x x := dotProduct_self_nonneg x
  have hlamx : 0 ≤ lamMin * dotProduct x x := mul_nonneg hlam.le hxx
  have hsq : (lamMin * dotProduct x x) ^ 2 ≤ (dotProduct x rhs) ^ 2 := by nlinarith
  have hcs : (dotProduct x rhs) ^ 2 ≤ dotProduct x x * dotProduct rhs rhs :=
    dotProduct_sq_le x rhs
  have hcomb : (lamMin ^ 2 * dotProduct x x) * dotProduct x x ≤
      dotProduct rhs rhs * dotProduct x x := by nlinarith
  rcases hxx.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact dotProduct_self_nonneg rhs
  · exact le_of_mul_le_mul_right hcomb hpos

/-- **Two-Sided Spectral Bounds Structure** for a symmetric positive-definite matrix `A`:
`0 < lamMin ≤ lamMax` and `lamMin (v · v) ≤ vᵀ A v ≤ lamMax (v · v)` for all `v`.
The ratio `lamMax / lamMin` is an upper bound on the spectral condition number `κ₂(A)`. -/
structure SpectralBounds {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (lamMin lamMax : ℝ) : Prop where
  symm : Matrix.transpose A = A
  lamMin_pos : 0 < lamMin
  lamMin_le_lamMax : lamMin ≤ lamMax
  lower : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v (A.mulVec v)
  upper : ∀ v : Fin m → ℝ, dotProduct v (A.mulVec v) ≤ lamMax * dotProduct v v

/-- Condition-number upper bound `κ = lamMax / lamMin ≥ 1`. -/
noncomputable def SpectralBounds.condBound {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lamMin lamMax : ℝ}
    (_ : SpectralBounds A lamMin lamMax) : ℝ :=
  lamMax / lamMin

theorem SpectralBounds.one_le_condBound {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lamMin lamMax : ℝ}
    (h : SpectralBounds A lamMin lamMax) : 1 ≤ h.condBound := by
  unfold SpectralBounds.condBound
  exact (one_le_div h.lamMin_pos).mpr h.lamMin_le_lamMax

theorem SpectralBounds.psd {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {lamMin lamMax : ℝ}
    (h : SpectralBounds A lamMin lamMax) (v : Fin m → ℝ) :
    0 ≤ dotProduct v (A.mulVec v) :=
  (mul_nonneg h.lamMin_pos.le (dotProduct_self_nonneg v)).trans (h.lower v)

/-! ### 2. Trace Upper Bound for PDDO Shape Matrices -/

/-- **Trace Formula for PDDO Shape Matrix**:
`tr(A_i) = ∑_j w_{ij} V_j ‖P(ξ_{ij})‖₂²`. -/
theorem shapeMatrix_trace_eq {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) :
    Matrix.trace (shapeMatrix sys i) =
      ∑ j : ι, sys.weight i j * sys.vol j * dotProduct (basisVec sys i j) (basisVec sys i j) := by
  simp only [Matrix.trace, Matrix.diag, shapeMatrix_apply, dotProduct, basisVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- **Trace Upper Bound on Shape-Matrix Quadratic Form (`λ_max ≤ tr(A_i)`)**:
When weights are nonnegative, `vᵀ A_i v ≤ tr(A_i) (v · v)` for all `v ∈ ℝ^m`. -/
theorem shapeMatrix_quadForm_le_trace {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j) (v : Fin m → ℝ) :
    dotProduct v ((shapeMatrix sys i).mulVec v) ≤
      Matrix.trace (shapeMatrix sys i) * dotProduct v v := by
  rw [shapeMatrix_quadForm, shapeMatrix_trace_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcs := dotProduct_sq_le v (basisVec sys i j)
  have hcoeff : 0 ≤ sys.weight i j * sys.vol j := mul_nonneg (hw j) (sys.vol_nonneg j)
  have h1 := mul_le_mul_of_nonneg_left hcs hcoeff
  calc sys.weight i j * sys.vol j * (dotProduct v (basisVec sys i j)) ^ 2
      ≤ sys.weight i j * sys.vol j * (dotProduct v v * dotProduct (basisVec sys i j) (basisVec sys i j)) := h1
    _ = sys.weight i j * sys.vol j * dotProduct (basisVec sys i j) (basisVec sys i j) * dotProduct v v := by ring

/-! ### 3. Crack-Tip Conditioning Degradation under Broken Bonds -/

/-- **Broken-Bond Energy at Particle `i`**:
`β_i = ∑_{j ∈ B_i} w_{ij} V_j ‖P(ξ_{ij})‖₂² = tr(A_i - A_i^dmg)`. -/
def brokenBondEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)] (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.filter (broken i),
    sys.weight i j * sys.vol j * dotProduct (basisVec sys i j) (basisVec sys i j)

theorem brokenBondEnergy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j) :
    0 ≤ brokenBondEnergy sys broken i := by
  unfold brokenBondEnergy
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (hw j) (sys.vol_nonneg j)) (dotProduct_self_nonneg _)

/-- Quadratic form of the broken-bond perturbation `Δ = A_i - A_i^dmg`:
`0 ≤ vᵀ Δ v ≤ brokenBondEnergy sys broken i * (v · v)`. -/
theorem damaged_shapeMatrix_diff_quadForm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j) (v : Fin m → ℝ) :
    0 ≤ dotProduct v ((shapeMatrix sys i - shapeMatrix (damagedSystem sys broken) i).mulVec v) ∧
    dotProduct v ((shapeMatrix sys i - shapeMatrix (damagedSystem sys broken) i).mulVec v) ≤
      brokenBondEnergy sys broken i * dotProduct v v := by
  have hdiff_eq :
      shapeMatrix sys i - shapeMatrix (damagedSystem sys broken) i =
        ∑ j ∈ Finset.univ.filter (broken i),
          (sys.weight i j * sys.vol j) • outerVec (basisVec sys i j) (basisVec sys i j) := by
    rw [damaged_shapeMatrix_eq_sub]
    abel
  have hquad :
      dotProduct v ((shapeMatrix sys i - shapeMatrix (damagedSystem sys broken) i).mulVec v) =
        ∑ j ∈ Finset.univ.filter (broken i),
          sys.weight i j * sys.vol j * (dotProduct v (basisVec sys i j)) ^ 2 := by
    rw [hdiff_eq, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, outerVec_mulVec, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm (basisVec sys i j) v]
    ring
  rw [hquad]
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hw j) (sys.vol_nonneg j)) (sq_nonneg _)
  · unfold brokenBondEnergy
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcs := dotProduct_sq_le v (basisVec sys i j)
    have hcoeff : 0 ≤ sys.weight i j * sys.vol j := mul_nonneg (hw j) (sys.vol_nonneg j)
    have h1 := mul_le_mul_of_nonneg_left hcs hcoeff
    calc sys.weight i j * sys.vol j * (dotProduct v (basisVec sys i j)) ^ 2
        ≤ sys.weight i j * sys.vol j * (dotProduct v v * dotProduct (basisVec sys i j) (basisVec sys i j)) := h1
      _ = sys.weight i j * sys.vol j * dotProduct (basisVec sys i j) (basisVec sys i j) * dotProduct v v := by ring

/-- **Weyl-Type Coercivity Lower Bound Near Crack Tips**:
If the undamaged shape matrix satisfies `lamMin (v · v) ≤ vᵀ A_i v`, then after breaking bonds
`broken i`, the damaged shape matrix satisfies
`(lamMin - brokenBondEnergy sys broken i) (v · v) ≤ vᵀ A_i^dmg v`. -/
theorem damaged_shapeMatrix_coercivity_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j)
    (lamMin : ℝ)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (v : Fin m → ℝ) :
    (lamMin - brokenBondEnergy sys broken i) * dotProduct v v ≤
      dotProduct v ((shapeMatrix (damagedSystem sys broken) i).mulVec v) := by
  have hdiff := (damaged_shapeMatrix_diff_quadForm_le sys broken i hw v).2
  rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
  have hlow := hcoerc v
  linarith

/-- **Crack-Tip Spectral & Condition-Number Bound**:
If `SpectralBounds (shapeMatrix sys i) lamMin lamMax` and `brokenBondEnergy sys broken i < lamMin`,
then `A_i^dmg` remains strictly positive definite with
`SpectralBounds A_i^dmg (lamMin - β) lamMax`, so its condition number is bounded by
`lamMax / (lamMin - β)`. -/
theorem damaged_shapeMatrix_spectralBounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j)
    {lamMin lamMax : ℝ}
    (hspec : SpectralBounds (shapeMatrix sys i) lamMin lamMax)
    (hsmall : brokenBondEnergy sys broken i < lamMin) :
    SpectralBounds (shapeMatrix (damagedSystem sys broken) i)
      (lamMin - brokenBondEnergy sys broken i) lamMax where
  symm := shapeMatrix_symmetric (damagedSystem sys broken) i
  lamMin_pos := sub_pos.mpr hsmall
  lamMin_le_lamMax := by
    have hβ := brokenBondEnergy_nonneg sys broken i hw
    linarith [hspec.lamMin_le_lamMax]
  lower := damaged_shapeMatrix_coercivity_lower_bound sys broken i hw lamMin hspec.lower
  upper := fun v => (damaged_shapeMatrix_quadForm_le sys broken i hw v).trans (hspec.upper v)

/-! ### 4. Boundary-Truncation Conditioning Degradation -/

/-- **Boundary-Truncation Deficit** comparing a truncated domain indicator `χ₁` against a full
interior reference indicator `χ₂` (`χ₁ ≤ χ₂`):
`δ_trunc = ∑_j w(j - i) (χ₂(j) - χ₁(j)) ‖P(j - i)‖₂²`. -/
def truncationDeficit {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys₁ gsys₂ : GridPDDOSystem G m) (i : G) : ℝ :=
  ∑ j : G, gsys₂.kernelWeight (j - i) * (gsys₂.chi j - gsys₁.chi j) *
    dotProduct (basisVec gsys₂.toPDDOSystem i j) (basisVec gsys₂.toPDDOSystem i j)

theorem truncationDeficit_nonneg {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys₁ gsys₂ : GridPDDOSystem G m)
    (hw : ∀ ξ, 0 ≤ gsys₂.kernelWeight ξ)
    (hchi : ∀ j, gsys₁.chi j ≤ gsys₂.chi j) (i : G) :
    0 ≤ truncationDeficit gsys₁ gsys₂ i := by
  unfold truncationDeficit
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (hw (j - i)) (sub_nonneg.mpr (hchi j))) (dotProduct_self_nonneg _)

/-- Quadratic form of the boundary-truncation deficit `A_i(χ₂) - A_i(χ₁)`:
`0 ≤ vᵀ (A_i(χ₂) - A_i(χ₁)) v ≤ truncationDeficit gsys₁ gsys₂ i * (v · v)`. -/
theorem truncated_shapeMatrix_diff_quadForm_le
    {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys₁ gsys₂ : GridPDDOSystem G m)
    (hweight : gsys₁.kernelWeight = gsys₂.kernelWeight)
    (hbasis : gsys₁.basis = gsys₂.basis)
    (hw : ∀ ξ, 0 ≤ gsys₂.kernelWeight ξ)
    (hchi : ∀ j, gsys₁.chi j ≤ gsys₂.chi j)
    (i : G) (v : Fin m → ℝ) :
    0 ≤ dotProduct v ((shapeMatrix gsys₂.toPDDOSystem i - shapeMatrix gsys₁.toPDDOSystem i).mulVec v) ∧
    dotProduct v ((shapeMatrix gsys₂.toPDDOSystem i - shapeMatrix gsys₁.toPDDOSystem i).mulVec v) ≤
      truncationDeficit gsys₁ gsys₂ i * dotProduct v v := by
  have hquad :
      dotProduct v ((shapeMatrix gsys₂.toPDDOSystem i - shapeMatrix gsys₁.toPDDOSystem i).mulVec v) =
        ∑ j : G, gsys₂.kernelWeight (j - i) * (gsys₂.chi j - gsys₁.chi j) *
          (dotProduct v (basisVec gsys₂.toPDDOSystem i j)) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, shapeMatrix_quadForm, shapeMatrix_quadForm,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold GridPDDOSystem.toPDDOSystem basisVec bond
    dsimp only [id_eq]
    rw [hweight, hbasis]
    ring
  rw [hquad]
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hw (j - i)) (sub_nonneg.mpr (hchi j))) (sq_nonneg _)
  · unfold truncationDeficit
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcs := dotProduct_sq_le v (basisVec gsys₂.toPDDOSystem i j)
    have hcoeff : 0 ≤ gsys₂.kernelWeight (j - i) * (gsys₂.chi j - gsys₁.chi j) :=
      mul_nonneg (hw (j - i)) (sub_nonneg.mpr (hchi j))
    have h1 := mul_le_mul_of_nonneg_left hcs hcoeff
    calc gsys₂.kernelWeight (j - i) * (gsys₂.chi j - gsys₁.chi j) *
            (dotProduct v (basisVec gsys₂.toPDDOSystem i j)) ^ 2
        ≤ gsys₂.kernelWeight (j - i) * (gsys₂.chi j - gsys₁.chi j) *
            (dotProduct v v * dotProduct (basisVec gsys₂.toPDDOSystem i j) (basisVec gsys₂.toPDDOSystem i j)) := h1
      _ = gsys₂.kernelWeight (j - i) * (gsys₂.chi j - gsys₁.chi j) *
            dotProduct (basisVec gsys₂.toPDDOSystem i j) (basisVec gsys₂.toPDDOSystem i j) * dotProduct v v := by ring

/-- **Weyl-Type Coercivity Lower Bound Near Domain Boundaries**:
`(lamMin - truncationDeficit gsys₁ gsys₂ i) (v · v) ≤ vᵀ A_i(χ₁) v`. -/
theorem truncated_shapeMatrix_coercivity_lower_bound
    {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys₁ gsys₂ : GridPDDOSystem G m)
    (hweight : gsys₁.kernelWeight = gsys₂.kernelWeight)
    (hbasis : gsys₁.basis = gsys₂.basis)
    (hw : ∀ ξ, 0 ≤ gsys₂.kernelWeight ξ)
    (hchi : ∀ j, gsys₁.chi j ≤ gsys₂.chi j)
    (i : G) (lamMin : ℝ)
    (hcoerc : ∀ v : Fin m → ℝ,
      lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix gsys₂.toPDDOSystem i).mulVec v))
    (v : Fin m → ℝ) :
    (lamMin - truncationDeficit gsys₁ gsys₂ i) * dotProduct v v ≤
      dotProduct v ((shapeMatrix gsys₁.toPDDOSystem i).mulVec v) := by
  have hdiff := (truncated_shapeMatrix_diff_quadForm_le gsys₁ gsys₂ hweight hbasis hw hchi i v).2
  rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
  have hlow := hcoerc v
  linarith

/-- **Boundary-Truncation Spectral & Condition-Number Bound**:
If the full interior shape matrix satisfies `SpectralBounds A_i(χ₂) lamMin lamMax` and
`truncationDeficit gsys₁ gsys₂ i < lamMin`, then the boundary-truncated shape matrix satisfies
`SpectralBounds A_i(χ₁) (lamMin - truncationDeficit) lamMax`, with condition-number upper bound
`lamMax / (lamMin - truncationDeficit)`. -/
theorem truncated_shapeMatrix_spectralBounds
    {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys₁ gsys₂ : GridPDDOSystem G m)
    (hweight : gsys₁.kernelWeight = gsys₂.kernelWeight)
    (hbasis : gsys₁.basis = gsys₂.basis)
    (hw : ∀ ξ, 0 ≤ gsys₂.kernelWeight ξ)
    (hchi : ∀ j, gsys₁.chi j ≤ gsys₂.chi j)
    (i : G) {lamMin lamMax : ℝ}
    (hspec : SpectralBounds (shapeMatrix gsys₂.toPDDOSystem i) lamMin lamMax)
    (hsmall : truncationDeficit gsys₁ gsys₂ i < lamMin) :
    SpectralBounds (shapeMatrix gsys₁.toPDDOSystem i)
      (lamMin - truncationDeficit gsys₁ gsys₂ i) lamMax where
  symm := shapeMatrix_symmetric gsys₁.toPDDOSystem i
  lamMin_pos := sub_pos.mpr hsmall
  lamMin_le_lamMax := by
    have hdef := truncationDeficit_nonneg gsys₁ gsys₂ hw hchi i
    linarith [hspec.lamMin_le_lamMax]
  lower := truncated_shapeMatrix_coercivity_lower_bound gsys₁ gsys₂ hweight hbasis hw hchi i
    lamMin hspec.lower
  upper := fun v =>
    (truncated_shapeMatrix_quadForm_le gsys₁ gsys₂ hweight hbasis hw hchi i v).trans (hspec.upper v)

/-! ### 5. Inverse Spectral Bounds & Relative Error Amplification -/

/-- **Spectral Bounds for the Inverse Matrix**:
If `SpectralBounds A lamMin lamMax` and `Ainv` is the two-sided inverse of `A`, then
`SpectralBounds Ainv (1 / lamMax) (1 / lamMin)`. -/
theorem inv_spectralBounds {m : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ)
    (_hleft : Ainv * A = 1) (hright : A * Ainv = 1)
    {lamMin lamMax : ℝ} (hspec : SpectralBounds A lamMin lamMax) :
    SpectralBounds Ainv (1 / lamMax) (1 / lamMin) := by
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hspec.lamMin_pos hspec.lamMin_le_lamMax
  have hsym_inv : Matrix.transpose Ainv = Ainv := by
    have h1 : Matrix.transpose Ainv * A = 1 := by
      calc Matrix.transpose Ainv * A
          = Matrix.transpose Ainv * Matrix.transpose A := by rw [hspec.symm]
        _ = Matrix.transpose (A * Ainv) := by rw [Matrix.transpose_mul]
        _ = Matrix.transpose (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [hright]
        _ = 1 := Matrix.transpose_one
    calc Matrix.transpose Ainv = Matrix.transpose Ainv * 1 := by rw [Matrix.mul_one]
      _ = Matrix.transpose Ainv * (A * Ainv) := by rw [hright]
      _ = (Matrix.transpose Ainv * A) * Ainv := by rw [Matrix.mul_assoc]
      _ = 1 * Ainv := by rw [h1]
      _ = Ainv := by rw [Matrix.one_mul]
  refine ⟨hsym_inv, one_div_pos.mpr hlamMax_pos,
    one_div_le_one_div_of_le hspec.lamMin_pos hspec.lamMin_le_lamMax, ?_, ?_⟩
  · intro u
    set x := Ainv.mulVec u
    have hAx : A.mulVec x = u := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    have hquad_eq : dotProduct u (Ainv.mulVec u) = dotProduct x (A.mulVec x) := by
      change dotProduct u x = dotProduct x (A.mulVec x)
      rw [hAx, dotProduct_comm]
    have hnorm_u : dotProduct u u ≤ lamMax ^ 2 * dotProduct x x := by
      rw [← hAx]
      exact symm_psd_mulVec_sq_norm_le A hspec.symm hspec.psd lamMax hlamMax_pos.le hspec.upper x
    have hcs := symm_psd_cauchy_schwarz A hspec.symm hspec.psd x (A.mulVec x)
    have h1 : dotProduct x (A.mulVec x) ≤ lamMax * dotProduct x x := hspec.upper x
    -- Use `(u · x) = xᵀ A x`, and `u · u = (A x) · (A x) = xᵀ A (A x) ≤ lamMax (xᵀ A x)` via:
    -- actually `(u · u)² = (xᵀ A u)² ≤ (xᵀ A x)(uᵀ A u) ≤ (xᵀ A x)(lamMax (u · u))`!
    have hcs_u := symm_psd_cauchy_schwarz A hspec.symm hspec.psd x u
    have hAu : dotProduct x (A.mulVec u) = dotProduct u u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hspec.symm, hAx]
    rw [hAu] at hcs_u
    have huAu : dotProduct u (A.mulVec u) ≤ lamMax * dotProduct u u := hspec.upper u
    have hprod : (dotProduct u u) ^ 2 ≤ dotProduct x (A.mulVec x) * (lamMax * dotProduct u u) :=
      hcs_u.trans (mul_le_mul_of_nonneg_left huAu (hspec.psd x))
    have hu_nonneg : 0 ≤ dotProduct u u := dotProduct_self_nonneg u
    rw [hquad_eq]
    rcases hu_nonneg.eq_or_lt with hu0 | hupos
    · rw [← hu0, mul_zero]
      exact hspec.psd x
    · have hdiv : dotProduct u u ≤ lamMax * dotProduct x (A.mulVec x) := by
        have hcomb : dotProduct u u * dotProduct u u ≤
            (lamMax * dotProduct x (A.mulVec x)) * dotProduct u u := by nlinarith
        exact le_of_mul_le_mul_right hcomb hupos
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ hlamMax_pos).mpr (by linarith)
  · intro u
    set x := Ainv.mulVec u
    have hAx : A.mulVec x = u := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
    have hquad_eq : dotProduct u (Ainv.mulVec u) = dotProduct x (A.mulVec x) := by
      change dotProduct u x = dotProduct x (A.mulVec x)
      rw [hAx, dotProduct_comm]
    have hcoerc_x : lamMin * dotProduct x x ≤ dotProduct x u := by
      have := hspec.lower x
      rwa [hAx] at this
    have hcs : (dotProduct x u) ^ 2 ≤ dotProduct x x * dotProduct u u := dotProduct_sq_le x u
    have hxu_nonneg : 0 ≤ dotProduct x u := by
      rw [← hAx]
      exact hspec.psd x
    have hmul : lamMin * (dotProduct x u) ^ 2 ≤ dotProduct x u * dotProduct u u := by
      have h1 : lamMin * (dotProduct x u) ^ 2 ≤ (lamMin * dotProduct x x) * dotProduct u u := by
        have := mul_le_mul_of_nonneg_left hcs hspec.lamMin_pos.le
        linarith
      have h2 : (lamMin * dotProduct x x) * dotProduct u u ≤ dotProduct x u * dotProduct u u :=
        mul_le_mul_of_nonneg_right hcoerc_x (dotProduct_self_nonneg u)
      exact h1.trans h2
    rw [hquad_eq, hAx]
    rcases hxu_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (one_div_nonneg.mpr hspec.lamMin_pos.le) (dotProduct_self_nonneg u)
    · have hle : lamMin * dotProduct x u ≤ dotProduct u u := by
        have hcomb : (lamMin * dotProduct x u) * dotProduct x u ≤
            dotProduct u u * dotProduct x u := by nlinarith
        exact le_of_mul_le_mul_right hcomb hpos
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hspec.lamMin_pos).mpr (by linarith)

/-- **Condition-Number Relative Error Amplification Bound (Multiplicative Form)**:
For `A x = rhs` and perturbed RHS `A dx = drhs` with `SpectralBounds A lamMin lamMax`,
`lamMin² ‖dx‖₂² ‖rhs‖₂² ≤ lamMax² ‖x‖₂² ‖drhs‖₂²`. -/
theorem linearSystem_relative_error_bound {m : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ)
    (hright : A * Ainv = 1)
    {lamMin lamMax : ℝ} (hspec : SpectralBounds A lamMin lamMax)
    (x dx rhs drhs : Fin m → ℝ)
    (hx : A.mulVec x = rhs) (hdx : A.mulVec dx = drhs)
    (hleft : Ainv * A = 1) :
    lamMin ^ 2 * dotProduct dx dx * dotProduct rhs rhs ≤
      lamMax ^ 2 * dotProduct x x * dotProduct drhs drhs := by
  have hdx_eq : dx = Ainv.mulVec drhs := by
    rw [← hdx, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have h1 : lamMin ^ 2 * dotProduct dx dx ≤ dotProduct drhs drhs := by
    rw [hdx_eq]
    exact symm_coercive_inv_sq_norm_le A Ainv hright lamMin hspec.lamMin_pos hspec.lower drhs
  have hlamMax_pos : 0 ≤ lamMax := (lt_of_lt_of_le hspec.lamMin_pos hspec.lamMin_le_lamMax).le
  have h2 : dotProduct rhs rhs ≤ lamMax ^ 2 * dotProduct x x := by
    rw [← hx]
    exact symm_psd_mulVec_sq_norm_le A hspec.symm hspec.psd lamMax hlamMax_pos hspec.upper x
  have hprod := mul_le_mul h1 h2 (dotProduct_self_nonneg rhs) (dotProduct_self_nonneg drhs)
  linarith

/-- **Condition-Number Relative Error Amplification Bound (Ratio Form)**:
`(‖dx‖₂² / ‖x‖₂²) ≤ (lamMax / lamMin)² * (‖drhs‖₂² / ‖rhs‖₂²)`. -/
theorem linearSystem_relative_error_ratio_le {m : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ)
    (hleft : Ainv * A = 1) (hright : A * Ainv = 1)
    {lamMin lamMax : ℝ} (hspec : SpectralBounds A lamMin lamMax)
    (x dx rhs drhs : Fin m → ℝ)
    (hx : A.mulVec x = rhs) (hdx : A.mulVec dx = drhs)
    (hx_pos : 0 < dotProduct x x) (hrhs_pos : 0 < dotProduct rhs rhs) :
    dotProduct dx dx / dotProduct x x ≤
      (lamMax / lamMin) ^ 2 * (dotProduct drhs drhs / dotProduct rhs rhs) := by
  have hmul := linearSystem_relative_error_bound A Ainv hright hspec x dx rhs drhs hx hdx hleft
  have hlam2 : 0 < lamMin ^ 2 := sq_pos_of_pos hspec.lamMin_pos
  have hdenom : 0 < lamMin ^ 2 * dotProduct x x * dotProduct rhs rhs :=
    mul_pos (mul_pos hlam2 hx_pos) hrhs_pos
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hx_pos (mul_pos hlam2 hrhs_pos)]
  linarith

/-- **PDDO Derivative Sensitivity to Moment-Vector Perturbation**:
If the shape matrix `A_i` has coercivity `lamMin > 0`, then perturbing the moment vector by `δm`
perturbs the PDDO derivative `bᵀ A_i⁻¹ m` by at most `(‖b‖₂ / lamMin) ‖δm‖₂`, i.e.,
`lamMin² * (bᵀ A_i⁻¹ δm)² ≤ (b · b) * (δm · δm)`. -/
theorem pddoOperator_moment_perturbation_bound
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (b δm : Fin m → ℝ) :
    lamMin ^ 2 * (dotProduct b (cert.invMatrix.mulVec δm)) ^ 2 ≤
      dotProduct b b * dotProduct δm δm := by
  have hcs := dotProduct_sq_le b (cert.invMatrix.mulVec δm)
  have hinv := shapeMatrix_inv_sq_norm_le sys i cert lamMin hlam hcoerc δm
  have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg lamMin)
  have h2 := mul_le_mul_of_nonneg_left hinv (dotProduct_self_nonneg b)
  linarith

end FFTPDDO
end PeriLean
