import PeriLean.FFTPDDO.Conditioning
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Woodbury Perturbation Bounds for Accumulated Broken Bonds (累积断键 Woodbury 扰动界)

This module formalizes exact perturbation bounds and nonsingularity guarantees for the
Woodbury low-rank inverse update `A_dmg⁻¹` after accumulated broken bonds:

1. **Exact Inverse Perturbation Identity (`inv_sub_inv_eq`)**:
   `A_dmg⁻¹ - A⁻¹ = A_dmg⁻¹ (A - A_dmg) A⁻¹`.
2. **Operator `ℓ²`-Norm Perturbation Bound (`woodbury_inv_perturbation_bound`)**:
   With undamaged coercivity `λ > 0` and accumulated broken-bond energy
   `β = brokenBondEnergy sys broken i < λ`,
   `‖(A_dmg⁻¹ - A⁻¹) v‖₂² ≤ (β / (λ (λ - β)))² ‖v‖₂²` for every `v ∈ ℝ^m`,
   together with the resulting PDDO derivative perturbation bound (`woodbury_pddo_diff_bound`).
3. **Capacitance Matrix Coercivity & Nonsingularity Guarantee
   (`capacitance_weighted_coercivity`, `capacitance_injective_of_energy_lt`)**:
   For `M = I_k + C Uᵀ A⁻¹ U` and `W = -C = diag(w_s V_s)`,
   `yᵀ (W M) y ≥ (1 - β / λ) ∑_s (w_s V_s) y_s²`.
   Consequently, whenever `β < λ` and every broken bond has positive weight `w_s V_s > 0`,
   `M` is injective (nonsingular), so the Woodbury solve cannot break down.
4. **Sequential (Batched) vs Single-Shot Accumulated Broken Bonds
   (`sequential_damagedSystem_shapeMatrix_eq`, `sequential_damagedSystem_momentVector_eq`,
    `sequential_woodbury_inv_eq_single_shot`, `accumulated_brokenBondEnergy_union_le`)**:
   In exact real arithmetic, sequential Woodbury updates across bond-breaking stages
   `B₁` then `B₂` yield the exact same inverse matrix as a single-shot Woodbury update
   for `B₁ ∪ B₂`, and `β(B₁ ∪ B₂) ≤ β(B₁) + β(B₂)`. Any drift between sequential
   Woodbury updates and direct recomputation is therefore purely floating-point rounding
   (checked numerically in `scripts/verify_conditioning_cfl_woodbury.py`).
-/

/-! ### 1. Exact Inverse Perturbation Identity & Operator-Norm Bound -/

/-- **Exact Resolvent / Inverse Perturbation Identity**:
`AdmgInv - Ainv = AdmgInv * (A - Admg) * Ainv`. -/
theorem inv_sub_inv_eq {m : ℕ}
    (A Ainv Admg AdmgInv : Matrix (Fin m) (Fin m) ℝ)
    (hA_right : A * Ainv = 1) (hAdmg_left : AdmgInv * Admg = 1) :
    AdmgInv - Ainv = AdmgInv * (A - Admg) * Ainv := by
  symm
  calc AdmgInv * (A - Admg) * Ainv
      = (AdmgInv * A - AdmgInv * Admg) * Ainv := by rw [Matrix.mul_sub]
    _ = (AdmgInv * A - 1) * Ainv := by rw [hAdmg_left]
    _ = AdmgInv * A * Ainv - 1 * Ainv := by rw [Matrix.sub_mul]
    _ = AdmgInv * (A * Ainv) - Ainv := by rw [Matrix.mul_assoc, Matrix.one_mul]
    _ = AdmgInv - Ainv := by rw [hA_right, Matrix.mul_one]

/-- **Woodbury Inverse Perturbation Bound for Accumulated Broken Bonds**:
If `A_i` is coercive with `lamMin > 0`, weights are nonnegative, and the accumulated broken-bond
energy satisfies `β = brokenBondEnergy sys broken i < lamMin`, then for ANY inverse certificate
`certDmg` of `damagedSystem sys broken` (in particular `damagedShapeMatrixCertificate`),
`‖(A_dmg⁻¹ - A⁻¹) v‖₂² ≤ (β / (lamMin * (lamMin - β)))² * ‖v‖₂²` for all `v ∈ ℝ^m`. -/
theorem woodbury_inv_perturbation_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j)
    (cert : ShapeMatrixCertificate sys i)
    (certDmg : ShapeMatrixCertificate (damagedSystem sys broken) i)
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (hsmall : brokenBondEnergy sys broken i < lamMin)
    (v : Fin m → ℝ) :
    dotProduct ((certDmg.invMatrix - cert.invMatrix).mulVec v)
        ((certDmg.invMatrix - cert.invMatrix).mulVec v) ≤
      (brokenBondEnergy sys broken i / (lamMin * (lamMin - brokenBondEnergy sys broken i))) ^ 2 *
        dotProduct v v := by
  set A := shapeMatrix sys i
  set Admg := shapeMatrix (damagedSystem sys broken) i
  set Δ := A - Admg
  set β := brokenBondEnergy sys broken i
  have hβ_nonneg : 0 ≤ β := brokenBondEnergy_nonneg sys broken i hw
  have hdiff_pos : 0 < lamMin - β := sub_pos.mpr hsmall
  have hres : certDmg.invMatrix - cert.invMatrix = certDmg.invMatrix * Δ * cert.invMatrix :=
    inv_sub_inv_eq A cert.invMatrix Admg certDmg.invMatrix cert.right_inverse certDmg.left_inverse
  have hΔ_symm : Matrix.transpose Δ = Δ := by
    dsimp only [Δ, A, Admg]
    rw [Matrix.transpose_sub, shapeMatrix_symmetric, shapeMatrix_symmetric]
  have hΔ_psd : ∀ z : Fin m → ℝ, 0 ≤ dotProduct z (Δ.mulVec z) :=
    fun z => (damaged_shapeMatrix_diff_quadForm_le sys broken i hw z).1
  have hΔ_upper : ∀ z : Fin m → ℝ, dotProduct z (Δ.mulVec z) ≤ β * dotProduct z z :=
    fun z => (damaged_shapeMatrix_diff_quadForm_le sys broken i hw z).2
  have hAdmg_coerc : ∀ z : Fin m → ℝ, (lamMin - β) * dotProduct z z ≤ dotProduct z (Admg.mulVec z) :=
    damaged_shapeMatrix_coercivity_lower_bound sys broken i hw lamMin hcoerc
  set u := cert.invMatrix.mulVec v
  set w := Δ.mulVec u
  have hmulVec : (certDmg.invMatrix - cert.invMatrix).mulVec v = certDmg.invMatrix.mulVec w := by
    rw [hres, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hmulVec]
  -- Step 1: `(lamMin - β)² ‖Admg⁻¹ w‖² ≤ ‖w‖²`
  have h1 : (lamMin - β) ^ 2 * dotProduct (certDmg.invMatrix.mulVec w) (certDmg.invMatrix.mulVec w) ≤
      dotProduct w w :=
    symm_coercive_inv_sq_norm_le Admg certDmg.invMatrix certDmg.right_inverse
      (lamMin - β) hdiff_pos hAdmg_coerc w
  -- Step 2: `‖w‖² = ‖Δ u‖² ≤ β² ‖u‖²`
  have h2 : dotProduct w w ≤ β ^ 2 * dotProduct u u :=
    symm_psd_mulVec_sq_norm_le Δ hΔ_symm hΔ_psd β hβ_nonneg hΔ_upper u
  -- Step 3: `lamMin² ‖u‖² = lamMin² ‖A⁻¹ v‖² ≤ ‖v‖²`
  have h3 : lamMin ^ 2 * dotProduct u u ≤ dotProduct v v :=
    shapeMatrix_inv_sq_norm_le sys i cert lamMin hlam hcoerc v
  have hdenom_pos : 0 < (lamMin * (lamMin - β)) ^ 2 :=
    sq_pos_of_pos (mul_pos hlam hdiff_pos)
  have hcomb : (lamMin * (lamMin - β)) ^ 2 *
      dotProduct (certDmg.invMatrix.mulVec w) (certDmg.invMatrix.mulVec w) ≤
      β ^ 2 * dotProduct v v := by
    have h12 : (lamMin - β) ^ 2 *
        dotProduct (certDmg.invMatrix.mulVec w) (certDmg.invMatrix.mulVec w) ≤
        β ^ 2 * dotProduct u u := h1.trans h2
    have hmul_lam := mul_le_mul_of_nonneg_left h12 (sq_nonneg lamMin)
    have hmul_β := mul_le_mul_of_nonneg_left h3 (sq_nonneg β)
    calc (lamMin * (lamMin - β)) ^ 2 *
            dotProduct (certDmg.invMatrix.mulVec w) (certDmg.invMatrix.mulVec w)
        = lamMin ^ 2 * ((lamMin - β) ^ 2 *
            dotProduct (certDmg.invMatrix.mulVec w) (certDmg.invMatrix.mulVec w)) := by ring
      _ ≤ lamMin ^ 2 * (β ^ 2 * dotProduct u u) := hmul_lam
      _ = β ^ 2 * (lamMin ^ 2 * dotProduct u u) := by ring
      _ ≤ β ^ 2 * dotProduct v v := hmul_β
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  linarith

/-- **PDDO Derivative Perturbation Bound under Accumulated Broken Bonds**:
`|bᵀ (A_dmg⁻¹ - A⁻¹) m|² ≤ (β / (lamMin * (lamMin - β)))² * ‖b‖₂² * ‖m‖₂²`. -/
theorem woodbury_pddo_diff_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j)
    (cert : ShapeMatrixCertificate sys i)
    (certDmg : ShapeMatrixCertificate (damagedSystem sys broken) i)
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (hsmall : brokenBondEnergy sys broken i < lamMin)
    (b m_vec : Fin m → ℝ) :
    (dotProduct b ((certDmg.invMatrix - cert.invMatrix).mulVec m_vec)) ^ 2 ≤
      (brokenBondEnergy sys broken i / (lamMin * (lamMin - brokenBondEnergy sys broken i))) ^ 2 *
        dotProduct b b * dotProduct m_vec m_vec := by
  have hcs := dotProduct_sq_le b ((certDmg.invMatrix - cert.invMatrix).mulVec m_vec)
  have hpert := woodbury_inv_perturbation_bound sys broken i hw cert certDmg lamMin hlam hcoerc
    hsmall m_vec
  have h1 := mul_le_mul_of_nonneg_left hpert (dotProduct_self_nonneg b)
  linarith

/-! ### 2. Capacitance Matrix Coercivity & Nonsingularity Guarantee -/

/-- Nonnegative diagonal weight matrix `W = -C = diag(w(i, j_s) V_{j_s})` for the `k` broken bonds. -/
def brokenWeightPosDiag {ι : Type*} [Fintype ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (brokenIdx : Fin k → ι) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun s => sys.weight i (brokenIdx s) * sys.vol (brokenIdx s)

/-- Helper: `brokenBondEnergy` expressed as a sum over `Fin k` via `brokenIdx`. -/
theorem brokenBondEnergy_eq_sum_fin
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (brokenIdx : Fin k → ι)
    (hinj : Function.Injective brokenIdx)
    (hmem : ∀ j : ι, broken i j ↔ ∃ s : Fin k, brokenIdx s = j) :
    brokenBondEnergy sys broken i =
      ∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) *
        dotProduct (basisVec sys i (brokenIdx s)) (basisVec sys i (brokenIdx s)) := by
  unfold brokenBondEnergy
  have hfilter : Finset.univ.filter (broken i) = Finset.univ.image brokenIdx := by
    ext j
    simp [hmem]
  rw [hfilter, Finset.sum_image (fun a _ b _ h => hinj h)]

/-- **Weighted Coercivity of the Woodbury Capacitance Matrix**:
Let `M = I_k + C Uᵀ A_i⁻¹ U` be the `k × k` capacitance matrix and `W = -C = diag(d_s)` with
`d_s = w(i, j_s) V_{j_s} ≥ 0`. Note `M W = W - W Uᵀ A_i⁻¹ U W` is symmetric.
If `A_i` is coercive with `lamMin > 0`, then for all `y ∈ ℝ^k`:
`(1 - β / lamMin) * (∑_s d_s y_s²) ≤ yᵀ (M W) y`. -/
theorem capacitance_weighted_coercivity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j)
    (cert : ShapeMatrixCertificate sys i)
    (brokenIdx : Fin k → ι)
    (hinj : Function.Injective brokenIdx)
    (hmem : ∀ j : ι, broken i j ↔ ∃ s : Fin k, brokenIdx s = j)
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (y : Fin k → ℝ) :
    (1 - brokenBondEnergy sys broken i / lamMin) *
        (∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * (y s) ^ 2) ≤
      dotProduct y
        (((1 + brokenWeightDiag sys i brokenIdx *
            Matrix.transpose (brokenBasisMatrix sys i brokenIdx) *
            cert.invMatrix * brokenBasisMatrix sys i brokenIdx) *
          brokenWeightPosDiag sys i brokenIdx).mulVec y) := by
  set U := brokenBasisMatrix sys i brokenIdx
  set C := brokenWeightDiag sys i brokenIdx
  set W := brokenWeightPosDiag sys i brokenIdx
  set d : Fin k → ℝ := fun s => sys.weight i (brokenIdx s) * sys.vol (brokenIdx s)
  have hd_nonneg : ∀ s, 0 ≤ d s := fun s => mul_nonneg (hw (brokenIdx s)) (sys.vol_nonneg (brokenIdx s))
  have hC_eq : C = -W := by
    ext s t
    simp only [C, W, brokenWeightDiag, brokenWeightPosDiag, Matrix.neg_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  have hWy : W.mulVec y = fun s => d s * y s := by
    ext s
    simp [W, brokenWeightPosDiag, Matrix.mulVec_diagonal, d]
  set z : Fin m → ℝ := U.mulVec (W.mulVec y)
  -- Step 1: Expand `yᵀ (M W) y = ∑ d_s y_s² - zᵀ A⁻¹ z`
  have hquad_expand :
      dotProduct y (((1 + C * Matrix.transpose U * cert.invMatrix * U) * W).mulVec y) =
        (∑ s : Fin k, d s * (y s) ^ 2) - dotProduct z (cert.invMatrix.mulVec z) := by
    have hW_symm : Matrix.transpose W = W := by
      dsimp only [W, brokenWeightPosDiag]
      exact Matrix.diagonal_transpose _
    have hsplit : (1 + C * Matrix.transpose U * cert.invMatrix * U) * W =
        W - W * Matrix.transpose U * cert.invMatrix * U * W := by
      rw [Matrix.add_mul, Matrix.one_mul, hC_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
    rw [hsplit, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · rw [hWy]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    · have hassoc :
          (W * Matrix.transpose U * cert.invMatrix * U * W).mulVec y =
            W.mulVec ((Matrix.transpose U).mulVec (cert.invMatrix.mulVec z)) := by
        dsimp only [z]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [hassoc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  -- Step 2: Upper bound `zᵀ A⁻¹ z ≤ (1 / lamMin) (z · z)`
  have hinv_quad : dotProduct z (cert.invMatrix.mulVec z) ≤ (1 / lamMin) * dotProduct z z := by
    set x := cert.invMatrix.mulVec z
    have hAx : (shapeMatrix sys i).mulVec x = z := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, cert.right_inverse, Matrix.one_mulVec]
    have hcoerc_x : lamMin * dotProduct x x ≤ dotProduct x z := by
      have := hcoerc x
      rwa [hAx] at this
    have hcs : (dotProduct x z) ^ 2 ≤ dotProduct x x * dotProduct z z := dotProduct_sq_le x z
    have hxz_nonneg : 0 ≤ dotProduct x z := by
      rw [← hAx]
      exact shapeMatrix_quadForm_nonneg sys i hw x
    have hcomm : dotProduct z x = dotProduct x z := dotProduct_comm z x
    change dotProduct z x ≤ (1 / lamMin) * dotProduct z z
    rw [hcomm]
    rcases hxz_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (one_div_nonneg.mpr hlam.le) (dotProduct_self_nonneg z)
    · have hcomb : (lamMin * dotProduct x z) * dotProduct x z ≤
          dotProduct z z * dotProduct x z := by
        have h1 := mul_le_mul_of_nonneg_left hcs hlam.le
        have h2 := mul_le_mul_of_nonneg_right hcoerc_x (dotProduct_self_nonneg z)
        nlinarith
      have hle : lamMin * dotProduct x z ≤ dotProduct z z := le_of_mul_le_mul_right hcomb hpos
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hlam).mpr (by linarith)
  -- Step 3: Upper bound `z · z ≤ β * (∑ d_s y_s²)` by Cauchy-Schwarz
  have hzz_le : dotProduct z z ≤
      brokenBondEnergy sys broken i * (∑ s : Fin k, d s * (y s) ^ 2) := by
    rw [brokenBondEnergy_eq_sum_fin sys broken i brokenIdx hinj hmem]
    have hz_coord : ∀ q : Fin m, z q = ∑ s : Fin k, (Real.sqrt (d s) * sys.basis q (bond sys i (brokenIdx s))) *
        (Real.sqrt (d s) * y s) := by
      intro q
      dsimp only [z]
      rw [hWy]
      simp only [U, brokenBasisMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsq : Real.sqrt (d s) * Real.sqrt (d s) = d s := Real.mul_self_sqrt (hd_nonneg s)
      calc sys.basis q (bond sys i (brokenIdx s)) * (d s * y s)
          = (Real.sqrt (d s) * Real.sqrt (d s)) * (sys.basis q (bond sys i (brokenIdx s)) * y s) := by
            rw [hsq]; ring
        _ = (Real.sqrt (d s) * sys.basis q (bond sys i (brokenIdx s))) * (Real.sqrt (d s) * y s) := by ring
    have hq_bound : ∀ q : Fin m, (z q) ^ 2 ≤
        (∑ s : Fin k, d s * (sys.basis q (bond sys i (brokenIdx s))) ^ 2) *
          (∑ s : Fin k, d s * (y s) ^ 2) := by
      intro q
      rw [hz_coord q]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun s => Real.sqrt (d s) * sys.basis q (bond sys i (brokenIdx s)))
        (fun s => Real.sqrt (d s) * y s)
      have h1 : ∑ s : Fin k, (Real.sqrt (d s) * sys.basis q (bond sys i (brokenIdx s))) ^ 2 =
          ∑ s : Fin k, d s * (sys.basis q (bond sys i (brokenIdx s))) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, Real.sq_sqrt (hd_nonneg s)]
      have h2 : ∑ s : Fin k, (Real.sqrt (d s) * y s) ^ 2 =
          ∑ s : Fin k, d s * (y s) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, Real.sq_sqrt (hd_nonneg s)]
      rwa [h1, h2] at hcs
    calc dotProduct z z
        = ∑ q : Fin m, (z q) ^ 2 := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q : Fin m, (∑ s : Fin k, d s * (sys.basis q (bond sys i (brokenIdx s))) ^ 2) *
            (∑ s : Fin k, d s * (y s) ^ 2) := Finset.sum_le_sum fun q _ => hq_bound q
      _ = (∑ q : Fin m, ∑ s : Fin k, d s * (sys.basis q (bond sys i (brokenIdx s))) ^ 2) *
            (∑ s : Fin k, d s * (y s) ^ 2) := by rw [← Finset.sum_mul]
      _ = (∑ s : Fin k, d s * dotProduct (basisVec sys i (brokenIdx s)) (basisVec sys i (brokenIdx s))) *
            (∑ s : Fin k, d s * (y s) ^ 2) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          unfold dotProduct basisVec
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
  -- Combine Steps 1, 2, 3
  rw [hquad_expand]
  have hbound : dotProduct z (cert.invMatrix.mulVec z) ≤
      (brokenBondEnergy sys broken i / lamMin) * (∑ s : Fin k, d s * (y s) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hzz_le (one_div_nonneg.mpr hlam.le)
    have h2 : (1 / lamMin) * (brokenBondEnergy sys broken i * (∑ s : Fin k, d s * (y s) ^ 2)) =
        (brokenBondEnergy sys broken i / lamMin) * (∑ s : Fin k, d s * (y s) ^ 2) := by ring
    exact hinv_quad.trans (h2 ▸ h1)
  linarith

/-- **Nonsingularity Guarantee for the Woodbury Capacitance Matrix**:
If every broken bond has strictly positive weight `w(i, j_s) V_{j_s} > 0` and
`brokenBondEnergy sys broken i < lamMin`, then the `k × k` capacitance matrix
`M = I_k + C Uᵀ A_i⁻¹ U` has trivial kernel (`M y = 0 → y = 0`), hence is invertible. -/
theorem capacitance_injective_of_energy_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j)
    (cert : ShapeMatrixCertificate sys i)
    (brokenIdx : Fin k → ι)
    (hinj : Function.Injective brokenIdx)
    (hmem : ∀ j : ι, broken i j ↔ ∃ s : Fin k, brokenIdx s = j)
    (hd_pos : ∀ s : Fin k, 0 < sys.weight i (brokenIdx s) * sys.vol (brokenIdx s))
    (lamMin : ℝ) (hlam : 0 < lamMin)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (hsmall : brokenBondEnergy sys broken i < lamMin)
    (y : Fin k → ℝ)
    (hMy : (1 + brokenWeightDiag sys i brokenIdx *
        Matrix.transpose (brokenBasisMatrix sys i brokenIdx) *
        cert.invMatrix * brokenBasisMatrix sys i brokenIdx).mulVec y = 0) :
    y = 0 := by
  set z : Fin k → ℝ := fun s => y s / (sys.weight i (brokenIdx s) * sys.vol (brokenIdx s))
  have hWz : (brokenWeightPosDiag sys i brokenIdx).mulVec z = y := by
    ext s
    simp only [brokenWeightPosDiag, Matrix.mulVec_diagonal, z]
    exact mul_div_cancel₀ (y s) (hd_pos s).ne'
  have hcoerc_cap := capacitance_weighted_coercivity sys broken i hw cert brokenIdx hinj hmem
    lamMin hlam hcoerc z
  have hrhs_zero :
      dotProduct z
        (((1 + brokenWeightDiag sys i brokenIdx *
            Matrix.transpose (brokenBasisMatrix sys i brokenIdx) *
            cert.invMatrix * brokenBasisMatrix sys i brokenIdx) *
          brokenWeightPosDiag sys i brokenIdx).mulVec z) = 0 := by
    rw [← Matrix.mulVec_mulVec, hWz, hMy, dotProduct_zero]
  rw [hrhs_zero] at hcoerc_cap
  have hfactor_pos : 0 < 1 - brokenBondEnergy sys broken i / lamMin := by
    have hlt : brokenBondEnergy sys broken i / lamMin < 1 := (div_lt_one hlam).mpr hsmall
    linarith
  have hsum_nonneg : 0 ≤ ∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * (z s) ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hd_pos s).le (sq_nonneg _)
  have hsum_zero : ∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * (z s) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * (z s) ^ 2 :=
      lt_of_le_of_ne hsum_nonneg (Ne.symm hne)
    have : 0 < (1 - brokenBondEnergy sys broken i / lamMin) *
        (∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * (z s) ^ 2) :=
      mul_pos hfactor_pos hpos
    linarith
  funext s
  have hterm : sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * (z s) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hd_pos t).le (sq_nonneg _))).mp
      hsum_zero s (Finset.mem_univ s)
  have hzsq : (z s) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (hd_pos s).ne'
  have hzs : z s = 0 := sq_eq_zero_iff.mp hzsq
  have hy_eq : y s = sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) * z s := by
    have := congrFun hWz s
    simpa [brokenWeightPosDiag, Matrix.mulVec_diagonal] using this.symm
  rw [hy_eq, hzs, mul_zero]
  rfl

/-! ### 3. Sequential (Batched) vs Single-Shot Accumulated Broken Bonds -/

/-- Breaking bonds in two stages `B₁` then `B₂` produces the exact same shape matrix as
breaking `B₁ ∪ B₂` in a single shot. -/
theorem sequential_damagedSystem_shapeMatrix_eq
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E)
    (B₁ B₂ : ι → ι → Prop) [∀ i j, Decidable (B₁ i j)] [∀ i j, Decidable (B₂ i j)]
    (i : ι) :
    shapeMatrix (damagedSystem (damagedSystem sys B₁) B₂) i =
      shapeMatrix (damagedSystem sys (fun x y => B₁ x y ∨ B₂ x y)) i := by
  unfold shapeMatrix damagedSystem basisVec bond
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : B₁ i j <;> by_cases h2 : B₂ i j <;> simp [h1, h2]

/-- Breaking bonds in two stages `B₁` then `B₂` produces the exact same moment vector as
breaking `B₁ ∪ B₂` in a single shot. -/
theorem sequential_damagedSystem_momentVector_eq
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E)
    (B₁ B₂ : ι → ι → Prop) [∀ i j, Decidable (B₁ i j)] [∀ i j, Decidable (B₂ i j)]
    (f : ι → ℝ) (i : ι) :
    momentVector (damagedSystem (damagedSystem sys B₁) B₂) f i =
      momentVector (damagedSystem sys (fun x y => B₁ x y ∨ B₂ x y)) f i := by
  funext q
  unfold momentVector damagedSystem bond
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : B₁ i j <;> by_cases h2 : B₂ i j <;> simp [h1, h2]

/-- **Exact Equivalence of Sequential vs Single-Shot Woodbury Inverse Certificates**:
In exact real arithmetic, any two-stage sequential Woodbury inverse certificate for `B₁` then `B₂`
is identical to the single-shot Woodbury inverse certificate for `B₁ ∪ B₂`. -/
theorem sequential_woodbury_inv_eq_single_shot
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E)
    (B₁ B₂ : ι → ι → Prop) [∀ i j, Decidable (B₁ i j)] [∀ i j, Decidable (B₂ i j)]
    (i : ι)
    (certSeq : ShapeMatrixCertificate (damagedSystem (damagedSystem sys B₁) B₂) i)
    (certUnion : ShapeMatrixCertificate (damagedSystem sys (fun x y => B₁ x y ∨ B₂ x y)) i) :
    certSeq.invMatrix = certUnion.invMatrix := by
  have hA : shapeMatrix (damagedSystem (damagedSystem sys B₁) B₂) i =
      shapeMatrix (damagedSystem sys (fun x y => B₁ x y ∨ B₂ x y)) i :=
    sequential_damagedSystem_shapeMatrix_eq sys B₁ B₂ i
  calc certSeq.invMatrix
      = certSeq.invMatrix * 1 := by rw [Matrix.mul_one]
    _ = certSeq.invMatrix *
          (shapeMatrix (damagedSystem sys (fun x y => B₁ x y ∨ B₂ x y)) i * certUnion.invMatrix) := by
        rw [certUnion.right_inverse]
    _ = (certSeq.invMatrix * shapeMatrix (damagedSystem (damagedSystem sys B₁) B₂) i) *
          certUnion.invMatrix := by
        rw [← hA, Matrix.mul_assoc]
    _ = 1 * certUnion.invMatrix := by rw [certSeq.left_inverse]
    _ = certUnion.invMatrix := by rw [Matrix.one_mul]

/-- **Subadditivity of Accumulated Broken-Bond Energy Across Stages**:
`β(B₁ ∪ B₂) ≤ β(B₁) + β(B₂)`. -/
theorem accumulated_brokenBondEnergy_union_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E)
    (B₁ B₂ : ι → ι → Prop) [∀ i j, Decidable (B₁ i j)] [∀ i j, Decidable (B₂ i j)]
    (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j) :
    brokenBondEnergy sys (fun x y => B₁ x y ∨ B₂ x y) i ≤
      brokenBondEnergy sys B₁ i + brokenBondEnergy sys B₂ i := by
  unfold brokenBondEnergy
  have hunion : Finset.univ.filter (fun j => B₁ i j ∨ B₂ i j) =
      Finset.univ.filter (B₁ i) ∪ Finset.univ.filter (B₂ i) := by
    ext j
    simp
  rw [hunion]
  have hinter_nonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (B₁ i) ∩ Finset.univ.filter (B₂ i),
      sys.weight i j * sys.vol j * dotProduct (basisVec sys i j) (basisVec sys i j) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw j) (sys.vol_nonneg j)) (dotProduct_self_nonneg _)
  have hsum := Finset.sum_union_inter
    (s₁ := Finset.univ.filter (B₁ i)) (s₂ := Finset.univ.filter (B₂ i))
    (f := fun j => sys.weight i j * sys.vol j * dotProduct (basisVec sys i j) (basisVec sys i j))
  linarith

end FFTPDDO
end PeriLean
