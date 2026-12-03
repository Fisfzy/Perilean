import PeriLean.FFTPDDO.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Broken-Bond Low-Rank Updates via Sherman-Morrison-Woodbury (断键的 Sherman-Morrison-Woodbury 低秩更新)

In peridynamic fracture simulations, bonds break dynamically (`μ(i, j) = 0` for `j ∈ B_i`).
Recomputing the shape matrix `A_i` via global FFT at every crack-growth step is unnecessary:
1. Breaking a set of bonds `B_i` modifies `A_i` by a low-rank subtraction and `m_i` by a
   sparse subtraction (`damaged_shapeMatrix_eq_sub`, `damaged_momentVector_eq_sub`).
2. The Sherman-Morrison rank-1 formula (`sherman_morrison_right_inv`, `sherman_morrison_left_inv`)
   and general Woodbury rank-`k` matrix identity (`woodbury_right_inv`, `woodbury_left_inv`)
   update `A_i⁻¹` using only a `k × k` capacitance matrix solve.
3. `damagedShapeMatrixCertificate` builds the exact `ShapeMatrixCertificate` for the damaged
   system from the undamaged (FFT-computed) certificate and the `k` broken bonds.
-/

/-- A PDDO system after breaking all bonds satisfying `broken i j`. -/
def damagedSystem {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)] :
    PDDOSystem ι m E where
  pos := sys.pos
  vol := sys.vol
  weight := fun i j => if broken i j then 0 else sys.weight i j
  basis := sys.basis
  vol_nonneg := sys.vol_nonneg

/-- **Additive Decomposition of Damaged Shape Matrix**:
`A_i^dmg = A_i - ∑_{j ∈ B_i} (w_{ij} V_j) P(ξ_{ij}) P(ξ_{ij})ᵀ`. -/
theorem damaged_shapeMatrix_eq_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)] (i : ι) :
    shapeMatrix (damagedSystem sys broken) i =
      shapeMatrix sys i -
        ∑ j ∈ Finset.univ.filter (broken i),
          (sys.weight i j * sys.vol j) • outerVec (basisVec sys i j) (basisVec sys i j) := by
  unfold shapeMatrix damagedSystem
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (broken i)
    (fun j => (sys.weight i j * sys.vol j) • outerVec (basisVec sys i j) (basisVec sys i j))).symm
  have hdmg :
      ∑ j : ι, ((if broken i j then 0 else sys.weight i j) * sys.vol j) •
          outerVec (basisVec sys i j) (basisVec sys i j) =
        ∑ j ∈ Finset.univ.filter (fun j => ¬broken i j),
          (sys.weight i j * sys.vol j) • outerVec (basisVec sys i j) (basisVec sys i j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (broken i)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (broken i),
          ((if broken i j then 0 else sys.weight i j) * sys.vol j) •
            outerVec (basisVec sys i j) (basisVec sys i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hb : broken i j := (Finset.mem_filter.mp hj).2
      simp [hb]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnb : ¬broken i j := (Finset.mem_filter.mp hj).2
    simp [hnb]
  change (∑ j : ι, ((if broken i j then 0 else sys.weight i j) * sys.vol j) •
      outerVec (basisVec sys i j) (basisVec sys i j)) = _
  rw [hdmg, hsplit]
  abel

/-- **Sparse Correction of Damaged Moment Vector**:
`m_i^dmg(q) = m_i(q) - ∑_{j ∈ B_i} f_j w_{ij} V_j P_q(ξ_{ij})`. -/
theorem damaged_momentVector_eq_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (f : ι → ℝ) (i : ι) (q : Fin m) :
    momentVector (damagedSystem sys broken) f i q =
      momentVector sys f i q -
        ∑ j ∈ Finset.univ.filter (broken i),
          f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j) := by
  unfold momentVector damagedSystem
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (broken i)
    (fun j => f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j))).symm
  have hdmg :
      ∑ j : ι, f j * (if broken i j then 0 else sys.weight i j) * sys.vol j *
          sys.basis q (bond sys i j) =
        ∑ j ∈ Finset.univ.filter (fun j => ¬broken i j),
          f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (broken i)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (broken i),
          f j * (if broken i j then 0 else sys.weight i j) * sys.vol j *
            sys.basis q (bond sys i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hb : broken i j := (Finset.mem_filter.mp hj).2
      simp [hb]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hnb : ¬broken i j := (Finset.mem_filter.mp hj).2
    simp [hnb]
  change (∑ j : ι, f j * (if broken i j then 0 else sys.weight i j) * sys.vol j *
      sys.basis q (bond sys i j)) = _
  rw [hdmg, hsplit]
  ring

/-! ### Woodbury Matrix Identity (No-`C⁻¹` Form) -/

/-- **Woodbury Matrix Identity (Right Inverse)**:
For invertible `A` (inverse `Ainv`) and invertible capacitance matrix
`M = I_k + C V Ainv U` (inverse `Minv`),
`(A + U C V) (Ainv - Ainv U Minv C V Ainv) = I_m`. -/
theorem woodbury_right_inv {m k : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin m) ℝ)
    (Minv : Matrix (Fin k) (Fin k) ℝ)
    (hA : A * Ainv = 1)
    (hM : (1 + C * V * Ainv * U) * Minv = 1) :
    (A + U * C * V) * (Ainv - Ainv * U * Minv * C * V * Ainv) = 1 := by
  have h1 : A * (Ainv - Ainv * U * Minv * C * V * Ainv) =
      1 - U * Minv * C * V * Ainv := by
    rw [Matrix.mul_sub, hA]
    congr 1
    simp only [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have h2 : (U * C * V) * (Ainv - Ainv * U * Minv * C * V * Ainv) =
      U * (C * V * Ainv - (C * V * Ainv * U) * Minv * C * V * Ainv) := by
    rw [Matrix.mul_sub, Matrix.mul_sub]
    congr 1 <;> simp only [Matrix.mul_assoc]
  have hM' : (C * V * Ainv * U) * Minv = 1 - Minv := by
    have hadd : Minv + (C * V * Ainv * U) * Minv = 1 := by
      simpa [Matrix.add_mul, Matrix.one_mul] using hM
    exact eq_sub_of_add_eq' hadd
  calc
    (A + U * C * V) * (Ainv - Ainv * U * Minv * C * V * Ainv)
        = (1 - U * Minv * C * V * Ainv) +
            U * (C * V * Ainv - (C * V * Ainv * U) * Minv * C * V * Ainv) := by
          rw [Matrix.add_mul, h1, h2]
    _ = (1 - U * Minv * C * V * Ainv) +
            U * (C * V * Ainv - (1 - Minv) * C * V * Ainv) := by
          rw [hM']
    _ = (1 - U * Minv * C * V * Ainv) + U * (Minv * C * V * Ainv) := by
          congr 2
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
          abel
    _ = 1 := by
          simp only [← Matrix.mul_assoc]
          abel

/-- **Woodbury Matrix Identity (Left Inverse)**:
`(Ainv - Ainv U Minv C V Ainv) (A + U C V) = I_m`. -/
theorem woodbury_left_inv {m k : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ)
    (V : Matrix (Fin k) (Fin m) ℝ)
    (Minv : Matrix (Fin k) (Fin k) ℝ)
    (hA : Ainv * A = 1)
    (hM : Minv * (1 + C * V * Ainv * U) = 1) :
    (Ainv - Ainv * U * Minv * C * V * Ainv) * (A + U * C * V) = 1 := by
  have h1 : (Ainv - Ainv * U * Minv * C * V * Ainv) * A =
      1 - Ainv * U * Minv * C * V := by
    rw [Matrix.sub_mul, hA]
    congr 1
    simp only [Matrix.mul_assoc, hA, Matrix.mul_one]
  have h2 : (Ainv - Ainv * U * Minv * C * V * Ainv) * (U * C * V) =
      Ainv * U * (1 - Minv * (C * V * Ainv * U)) * C * V := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hM' : Minv * (C * V * Ainv * U) = 1 - Minv := by
    have hadd : Minv + Minv * (C * V * Ainv * U) = 1 := by
      simpa [Matrix.mul_add, Matrix.mul_one] using hM
    exact eq_sub_of_add_eq' hadd
  calc
    (Ainv - Ainv * U * Minv * C * V * Ainv) * (A + U * C * V)
        = (1 - Ainv * U * Minv * C * V) +
            Ainv * U * (1 - Minv * (C * V * Ainv * U)) * C * V := by
          rw [Matrix.mul_add, h1, h2]
    _ = (1 - Ainv * U * Minv * C * V) +
            Ainv * U * (1 - (1 - Minv)) * C * V := by
          rw [hM']
    _ = (1 - Ainv * U * Minv * C * V) + Ainv * U * Minv * C * V := by
          have : (1 : Matrix (Fin k) (Fin k) ℝ) - (1 - Minv) = Minv := by abel
          rw [this]
    _ = 1 := by abel

/-! ### Sherman-Morrison Rank-1 Specialization (Single Broken Bond) -/

/-- Helper: outer product multiplication `(outerVec u v) * (outerVec w z) = (v · w) • outerVec u z`. -/
theorem outerVec_mul_outerVec {m : ℕ} (u v w z : Fin m → ℝ) :
    outerVec u v * outerVec w z = (dotProduct v w) • outerVec u z := by
  ext q r
  simp only [Matrix.mul_apply, outerVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem mul_outerVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    M * outerVec u v = outerVec (M.mulVec u) v := by
  ext q r
  simp only [Matrix.mul_apply, outerVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem outerVec_mul {m : ℕ} (u v : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    outerVec u v * M = outerVec u (Matrix.vecMul v M) := by
  ext q r
  simp only [Matrix.mul_apply, outerVec_apply, Matrix.vecMul, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Sherman-Morrison Rank-1 Formula (Right Inverse)**:
If `d = 1 + α (vᵀ A⁻¹ u) ≠ 0`, then
`(A + α u vᵀ) (A⁻¹ - (α / d) (A⁻¹ u) (vᵀ A⁻¹)) = I`. -/
theorem sherman_morrison_right_inv {m : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) (α : ℝ)
    (hA : A * Ainv = 1)
    (hd : 1 + α * dotProduct v (Ainv.mulVec u) ≠ 0) :
    (A + α • outerVec u v) *
      (Ainv - (α / (1 + α * dotProduct v (Ainv.mulVec u))) •
        outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv)) = 1 := by
  set d := 1 + α * dotProduct v (Ainv.mulVec u)
  have hAu : A.mulVec (Ainv.mulVec u) = u := by
    rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  calc
    (A + α • outerVec u v) *
        (Ainv - (α / d) • outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv))
        = A * Ainv - (α / d) • (A * outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv)) +
          (α • (outerVec u v * Ainv) -
            (α * (α / d)) • (outerVec u v * outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv))) := by
          rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 - (α / d) • outerVec u (Matrix.vecMul v Ainv) +
          (α • outerVec u (Matrix.vecMul v Ainv) -
            (α * (α / d) * dotProduct v (Ainv.mulVec u)) •
              outerVec u (Matrix.vecMul v Ainv)) := by
          rw [hA, mul_outerVec, hAu, outerVec_mul, outerVec_mul_outerVec, smul_smul]
    _ = 1 + (α - α / d - α * (α / d) * dotProduct v (Ainv.mulVec u)) •
          outerVec u (Matrix.vecMul v Ainv) := by
          ext q r
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = 1 := by
          have hcoeff : α - α / d - α * (α / d) * dotProduct v (Ainv.mulVec u) = 0 := by
            have hd' : d = 1 + α * dotProduct v (Ainv.mulVec u) := rfl
            field_simp [hd]
            rw [hd']
            ring
          rw [hcoeff, zero_smul, add_zero]

/-- **Sherman-Morrison Rank-1 Formula (Left Inverse)**:
`(A⁻¹ - (α / d) (A⁻¹ u) (vᵀ A⁻¹)) (A + α u vᵀ) = I`. -/
theorem sherman_morrison_left_inv {m : ℕ}
    (A Ainv : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) (α : ℝ)
    (hA : Ainv * A = 1)
    (hd : 1 + α * dotProduct v (Ainv.mulVec u) ≠ 0) :
    (Ainv - (α / (1 + α * dotProduct v (Ainv.mulVec u))) •
        outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv)) *
      (A + α • outerVec u v) = 1 := by
  set d := 1 + α * dotProduct v (Ainv.mulVec u)
  have hvA : Matrix.vecMul (Matrix.vecMul v Ainv) A = v := by
    rw [Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
  have hdot : dotProduct (Matrix.vecMul v Ainv) u = dotProduct v (Ainv.mulVec u) :=
    (Matrix.dotProduct_mulVec v Ainv u).symm
  calc
    (Ainv - (α / d) • outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv)) *
        (A + α • outerVec u v)
        = Ainv * A + α • (Ainv * outerVec u v) -
          ((α / d) • (outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv) * A) +
            ((α / d) * α) •
              (outerVec (Ainv.mulVec u) (Matrix.vecMul v Ainv) * outerVec u v)) := by
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 + α • outerVec (Ainv.mulVec u) v -
          ((α / d) • outerVec (Ainv.mulVec u) v +
            ((α / d) * α * dotProduct v (Ainv.mulVec u)) •
              outerVec (Ainv.mulVec u) v) := by
          rw [hA, mul_outerVec, outerVec_mul, hvA, outerVec_mul_outerVec, hdot, smul_smul]
    _ = 1 + (α - α / d - (α / d) * α * dotProduct v (Ainv.mulVec u)) •
          outerVec (Ainv.mulVec u) v := by
          ext q r
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = 1 := by
          have hcoeff : α - α / d - (α / d) * α * dotProduct v (Ainv.mulVec u) = 0 := by
            have hd' : d = 1 + α * dotProduct v (Ainv.mulVec u) := rfl
            field_simp [hd]
            rw [hd']
            ring
          rw [hcoeff, zero_smul, add_zero]

/-! ### Instantiation to `k` Broken Bonds at Particle `i` -/

/-- Basis matrix `U ∈ ℝ^{m × k}` whose `s`-th column is `P(ξ_{i, j_s})` for broken bond `s`. -/
def brokenBasisMatrix {ι : Type*} [Fintype ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (brokenIdx : Fin k → ι) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun q s => sys.basis q (bond sys i (brokenIdx s))

/-- Diagonal weight matrix `C ∈ ℝ^{k × k}` with `C_{ss} = -w(i, j_s) V_{j_s}`. -/
def brokenWeightDiag {ι : Type*} [Fintype ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (brokenIdx : Fin k → ι) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun s => -(sys.weight i (brokenIdx s) * sys.vol (brokenIdx s))

/-- **Woodbury Form of Damaged Shape Matrix**:
If `brokenIdx : Fin k → ι` injects onto the broken neighbors `{j | broken i j}`, then
`A_i^dmg = A_i + U C Uᵀ`. -/
theorem damaged_shapeMatrix_eq_woodbury_form
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (brokenIdx : Fin k → ι)
    (hinj : Function.Injective brokenIdx)
    (hmem : ∀ j : ι, broken i j ↔ ∃ s : Fin k, brokenIdx s = j) :
    shapeMatrix (damagedSystem sys broken) i =
      shapeMatrix sys i +
        brokenBasisMatrix sys i brokenIdx * brokenWeightDiag sys i brokenIdx *
          Matrix.transpose (brokenBasisMatrix sys i brokenIdx) := by
  rw [damaged_shapeMatrix_eq_sub]
  have hfilter : Finset.univ.filter (broken i) = Finset.univ.image brokenIdx := by
    ext j
    simp [hmem]
  rw [hfilter, Finset.sum_image (fun a _ b _ h => hinj h)]
  ext q r
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    outerVec_apply, basisVec, smul_eq_mul, Matrix.mul_apply, brokenBasisMatrix,
    brokenWeightDiag, Matrix.of_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  have hsum :
      ∑ s : Fin k, (∑ t : Fin k, sys.basis q (bond sys i (brokenIdx t)) *
          (if t = s then -(sys.weight i (brokenIdx t) * sys.vol (brokenIdx t)) else 0)) *
          sys.basis r (bond sys i (brokenIdx s)) =
        -(∑ s : Fin k, sys.weight i (brokenIdx s) * sys.vol (brokenIdx s) *
          (sys.basis q (bond sys i (brokenIdx s)) * sys.basis r (bond sys i (brokenIdx s)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte]
      ring
    · intro t _ hts
      simp [hts]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [hsum]
  ring

/-- **Damaged Shape Matrix Invertibility Certificate via Woodbury**:
Given the undamaged (FFT-computed) `ShapeMatrixCertificate sys i` and the inverse `Minv` of
the `k × k` capacitance matrix `I_k + C Uᵀ A_i⁻¹ U`, constructs the exact
`ShapeMatrixCertificate` for `damagedSystem sys broken` at particle `i`. -/
def damagedShapeMatrixCertificate
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m k : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (broken : ι → ι → Prop) [∀ i j, Decidable (broken i j)]
    (i : ι) (cert : ShapeMatrixCertificate sys i)
    (brokenIdx : Fin k → ι)
    (hinj : Function.Injective brokenIdx)
    (hmem : ∀ j : ι, broken i j ↔ ∃ s : Fin k, brokenIdx s = j)
    (Minv : Matrix (Fin k) (Fin k) ℝ)
    (hM_right :
      (1 + brokenWeightDiag sys i brokenIdx *
        Matrix.transpose (brokenBasisMatrix sys i brokenIdx) *
        cert.invMatrix * brokenBasisMatrix sys i brokenIdx) * Minv = 1)
    (hM_left :
      Minv * (1 + brokenWeightDiag sys i brokenIdx *
        Matrix.transpose (brokenBasisMatrix sys i brokenIdx) *
        cert.invMatrix * brokenBasisMatrix sys i brokenIdx) = 1) :
    ShapeMatrixCertificate (damagedSystem sys broken) i where
  invMatrix :=
    cert.invMatrix -
      cert.invMatrix * brokenBasisMatrix sys i brokenIdx * Minv *
        brokenWeightDiag sys i brokenIdx *
        Matrix.transpose (brokenBasisMatrix sys i brokenIdx) * cert.invMatrix
  left_inverse := by
    rw [damaged_shapeMatrix_eq_woodbury_form sys broken i brokenIdx hinj hmem]
    exact woodbury_left_inv (shapeMatrix sys i) cert.invMatrix
      (brokenBasisMatrix sys i brokenIdx) (brokenWeightDiag sys i brokenIdx)
      (Matrix.transpose (brokenBasisMatrix sys i brokenIdx)) Minv
      cert.left_inverse hM_left
  right_inverse := by
    rw [damaged_shapeMatrix_eq_woodbury_form sys broken i brokenIdx hinj hmem]
    exact woodbury_right_inv (shapeMatrix sys i) cert.invMatrix
      (brokenBasisMatrix sys i brokenIdx) (brokenWeightDiag sys i brokenIdx)
      (Matrix.transpose (brokenBasisMatrix sys i brokenIdx)) Minv
      cert.right_inverse hM_right

end FFTPDDO
end PeriLean
