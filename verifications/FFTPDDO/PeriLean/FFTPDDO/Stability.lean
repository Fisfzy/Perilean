import PeriLean.FFTPDDO.BrokenBonds
import PeriLean.FFTPDDO.Convolution
import PeriLean.FFTPDDO.Symbol
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Stability, Explicit Time-Step Bounds & Shape-Matrix Conditioning (稳定性与条件数分析)

This module formalizes:
1. Discrete `ℓ^∞` operator bound `|D^b f(x_i)| ≤ (∑_j |g^b(ξ_{ij})| V_j) · M` (`pddoOperator_abs_le`).
2. Explicit central-difference von Neumann stability criterion:
   for a real non-positive second-order symbol `σ₂(k) ≤ 0`,
   `|1 + Δt² c² σ₂(k) / 2| ≤ 1 ↔ Δt² c² (-σ₂(k)) ≤ 4` (`centralDifference_cfl_iff`),
   and the uniform wavenumber-independent sufficient CFL bound from the L¹-norm of the
   PD function (`centralDifference_cfl_of_pdNorm`).
3. **Loewner Monotonicity of the Shape Matrix** under bond breaking (`damaged_shapeMatrix_quadForm_le`)
   and under domain truncation (`truncated_shapeMatrix_quadForm_le`), explaining why
   shape-matrix conditioning degrades near domain boundaries and cracks.
4. **Coercivity / Inverse Stability Bound**: if `λ_min (v · v) ≤ vᵀ A_i v` (`λ_min > 0`),
   then `λ_min² (‖A_i⁻¹ m‖₂²) ≤ ‖m‖₂²` (`shapeMatrix_inv_sq_norm_le`).
-/

/-- Discrete `ℓ¹`-norm of the PD function at particle `i`: `∑_j |g^b(ξ_{ij})| V_j`. -/
def pdFunctionL1Norm {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) : ℝ :=
  ∑ j : ι, |pdFunction sys i cert b j| * sys.vol j

theorem pdFunctionL1Norm_nonneg {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) :
    0 ≤ pdFunctionL1Norm sys i cert b := by
  unfold pdFunctionL1Norm
  exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sys.vol_nonneg j)

/-- **Discrete `ℓ^∞` Operator Bound**:
If `|f j| ≤ M` for all `j`, then `|D^b f(x_i)| ≤ (∑_j |g^b(ξ_{ij})| V_j) · M`. -/
theorem pddoOperator_abs_le {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (f : ι → ℝ) (M : ℝ) (hM : ∀ j, |f j| ≤ M) :
    |pddoOperator sys i cert b f| ≤ pdFunctionL1Norm sys i cert b * M := by
  unfold pddoOperator pdFunctionL1Norm
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sys.vol_nonneg j)]
  have h1 : |f j| * |pdFunction sys i cert b j| * sys.vol j =
      (|pdFunction sys i cert b j| * sys.vol j) * |f j| := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hM j) (mul_nonneg (abs_nonneg _) (sys.vol_nonneg j))

/-! ### Explicit Central-Difference von Neumann CFL Stability -/

/-- **Central-Difference von Neumann Stability Equivalence**:
For real wave speed `c`, time step `dt`, and real non-positive Fourier symbol `σ ≤ 0`,
the central-difference amplification condition `|1 + dt² c² σ / 2| ≤ 1` holds if and only if
`dt² c² (-σ) ≤ 4`. -/
theorem centralDifference_cfl_iff (dt c σ : ℝ) (hσ : σ ≤ 0) :
    |1 + dt ^ 2 * c ^ 2 * σ / 2| ≤ 1 ↔ dt ^ 2 * c ^ 2 * (-σ) ≤ 4 := by
  have hnonneg : 0 ≤ dt ^ 2 * c ^ 2 * (-σ) :=
    mul_nonneg (mul_nonneg (sq_nonneg dt) (sq_nonneg c)) (neg_nonneg.mpr hσ)
  rw [abs_le]
  constructor
  · intro ⟨hlo, _⟩
    linarith
  · intro hbound
    constructor <;> linarith

/-- **Sufficient Explicit Time-Step Bound from PD Function L¹-Norm**:
If the Fourier symbol `σ(k)` is real and non-positive at wavenumber `k`
(`(σ k).im = 0` and `(σ k).re ≤ 0`) and `dt² c² (∑_j |g^b(ξ_{ij})| V_j) ≤ 4`,
then the central-difference scheme satisfies `|1 + dt² c² Re(σ(k)) / 2| ≤ 1`. -/
theorem centralDifference_cfl_of_pdNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (dt c k : ℝ)
    (hreal : (fourierSymbol sys i cert b k).im = 0)
    (hnonpos : (fourierSymbol sys i cert b k).re ≤ 0)
    (hcfl : dt ^ 2 * c ^ 2 * pdFunctionL1Norm sys i cert b ≤ 4) :
    |1 + dt ^ 2 * c ^ 2 * (fourierSymbol sys i cert b k).re / 2| ≤ 1 := by
  rw [centralDifference_cfl_iff dt c (fourierSymbol sys i cert b k).re hnonpos]
  have hnorm_eq : -(fourierSymbol sys i cert b k).re = ‖fourierSymbol sys i cert b k‖ := by
    have hre_abs : |(fourierSymbol sys i cert b k).re| = ‖fourierSymbol sys i cert b k‖ := by
      have hcast : fourierSymbol sys i cert b k = ((fourierSymbol sys i cert b k).re : ℂ) := by
        apply Complex.ext <;> simp [hreal]
      conv_rhs => rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hre_abs, abs_of_nonpos hnonpos]
  have hle : -(fourierSymbol sys i cert b k).re ≤ pdFunctionL1Norm sys i cert b := by
    rw [hnorm_eq]
    exact fourierSymbol_norm_le sys i cert b k
  have hmul :
      dt ^ 2 * c ^ 2 * -(fourierSymbol sys i cert b k).re ≤
        dt ^ 2 * c ^ 2 * pdFunctionL1Norm sys i cert b :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg (sq_nonneg dt) (sq_nonneg c))
  exact hmul.trans hcfl

/-! ### Shape-Matrix Loewner Monotonicity & Conditioning Bounds -/

/-- **Loewner Monotonicity under Bond Breaking (断键下形状矩阵的 Loewner 单调性)**:
Breaking bonds can only decrease the quadratic form of the shape matrix:
`vᵀ A_i^dmg v ≤ vᵀ A_i v` for all `v ∈ ℝ^m`. -/
theorem damaged_shapeMatrix_quadForm_le
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j) (v : Fin m → ℝ) :
    dotProduct v ((shapeMatrix (damagedSystem sys broken) i).mulVec v) ≤
      dotProduct v ((shapeMatrix sys i).mulVec v) := by
  rw [shapeMatrix_quadForm, shapeMatrix_quadForm]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold damagedSystem basisVec bond
  dsimp only
  by_cases hb : broken i j
  · simp only [hb, ↓reduceIte, zero_mul]
    exact mul_nonneg (mul_nonneg (hw j) (sys.vol_nonneg j)) (sq_nonneg _)
  · simp only [hb, ↓reduceIte, le_refl]

/-- **Loewner Monotonicity under Domain Truncation (边界截断下形状矩阵的 Loewner 单调性)**:
If `χ₁ ≤ χ₂` pointwise (e.g. a boundary-truncated domain compared to a full interior family)
and the kernel weight is nonnegative, then `vᵀ A_i(χ₁) v ≤ vᵀ A_i(χ₂) v`. -/
theorem truncated_shapeMatrix_quadForm_le
    {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys₁ gsys₂ : GridPDDOSystem G m)
    (hweight : gsys₁.kernelWeight = gsys₂.kernelWeight)
    (hbasis : gsys₁.basis = gsys₂.basis)
    (hw : ∀ ξ, 0 ≤ gsys₂.kernelWeight ξ)
    (hchi : ∀ j, gsys₁.chi j ≤ gsys₂.chi j)
    (i : G) (v : Fin m → ℝ) :
    dotProduct v ((shapeMatrix gsys₁.toPDDOSystem i).mulVec v) ≤
      dotProduct v ((shapeMatrix gsys₂.toPDDOSystem i).mulVec v) := by
  rw [shapeMatrix_quadForm, shapeMatrix_quadForm]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold GridPDDOSystem.toPDDOSystem basisVec bond
  dsimp only [id_eq]
  rw [hweight, hbasis]
  have hsq : 0 ≤ (dotProduct v fun q => gsys₂.basis q (j - i)) ^ 2 := sq_nonneg _
  have h1 : gsys₂.kernelWeight (j - i) * gsys₁.chi j ≤
      gsys₂.kernelWeight (j - i) * gsys₂.chi j :=
    mul_le_mul_of_nonneg_left (hchi j) (hw (j - i))
  exact mul_le_mul_of_nonneg_right h1 hsq

/-- Cauchy-Schwarz inequality for finite `dotProduct` on `Fin m → ℝ`. -/
theorem dotProduct_sq_le {m : ℕ} (u v : Fin m → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  unfold dotProduct
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- **Coercivity / Inverse Stability Bound (形状矩阵逆的强制性稳定性上界)**:
If `A_i` is coercive with lower bound `λ_min > 0`, i.e., `λ_min (v · v) ≤ vᵀ A_i v` for all `v`,
then for any moment vector `rhs` and `x = A_i⁻¹ rhs`,
`λ_min² · (x · x) ≤ rhs · rhs` (equivalently `‖A_i⁻¹ rhs‖₂ ≤ (1 / λ_min) ‖rhs‖₂`). -/
theorem shapeMatrix_inv_sq_norm_le
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (rhs : Fin m → ℝ) :
    lamMin ^ 2 * dotProduct (cert.invMatrix.mulVec rhs) (cert.invMatrix.mulVec rhs) ≤
      dotProduct rhs rhs := by
  set x := cert.invMatrix.mulVec rhs
  have hAx : (shapeMatrix sys i).mulVec x = rhs := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, cert.right_inverse, Matrix.one_mulVec]
  have h1 : lamMin * dotProduct x x ≤ dotProduct x rhs := by
    have := hcoerc x
    rwa [hAx] at this
  have hxx : 0 ≤ dotProduct x x :=
    Finset.sum_nonneg fun q _ => mul_self_nonneg (x q)
  have hlamx_nonneg : 0 ≤ lamMin * dotProduct x x := mul_nonneg hlam.le hxx
  have hsq : (lamMin * dotProduct x x) ^ 2 ≤ (dotProduct x rhs) ^ 2 := by
    nlinarith
  have hcs : (dotProduct x rhs) ^ 2 ≤ dotProduct x x * dotProduct rhs rhs :=
    dotProduct_sq_le x rhs
  have hcomb : (lamMin ^ 2 * dotProduct x x) * dotProduct x x ≤
      dotProduct rhs rhs * dotProduct x x := by
    nlinarith
  rcases hxx.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact Finset.sum_nonneg fun q _ => mul_self_nonneg (rhs q)
  · exact le_of_mul_le_mul_right hcomb hpos

end FFTPDDO
end PeriLean
