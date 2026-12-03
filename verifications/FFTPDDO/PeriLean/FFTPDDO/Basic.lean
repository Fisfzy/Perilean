import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# PDDO Core Formulation (近场动力学微分算子核心定义与正交性)

This module formalizes the finite-particle Peridynamic Differential Operator (PDDO)
for an arbitrary finite polynomial basis `P : Fin m → E → ℝ`:
- Shape matrix `A_i = ∑_j w_{ij} V_j P(ξ_{ij}) P(ξ_{ij})ᵀ` (形状矩阵)
- Moment vector `m_i = ∑_j f_j w_{ij} V_j P(ξ_{ij})` (矩向量)
- PD functions `g^p(ξ_{ij}) = (a_iᵀ P(ξ_{ij})) w_{ij}` with `a_i = A_i⁻¹ b_p` (PD 函数)
- Orthogonality condition `∑_j P_r(ξ_{ij}) g^p(ξ_{ij}) V_j = b_p(r)` (正交性条件)
- Moment-vector factorization `D^p f(x_i) = b_pᵀ A_i⁻¹ m_i` (矩向量因式分解)
- Polynomial reproducibility (多项式精确重构)
-/

/-- Outer product `u vᵀ` of two vectors in `ℝ^m`. -/
def outerVec {m : ℕ} (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun q r => u q * v r

@[simp]
theorem outerVec_apply {m : ℕ} (u v : Fin m → ℝ) (q r : Fin m) :
    outerVec u v q r = u q * v r := rfl

theorem outerVec_transpose {m : ℕ} (u v : Fin m → ℝ) :
    Matrix.transpose (outerVec u v) = outerVec v u := by
  ext q r
  simp [outerVec, mul_comm]

theorem outerVec_mulVec {m : ℕ} (u v w : Fin m → ℝ) :
    (outerVec u v).mulVec w = (dotProduct v w) • u := by
  ext q
  simp only [Matrix.mulVec, dotProduct, outerVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- A finite-particle PDDO system with particle index type `ι`, `m` basis functions,
and reference coordinates in an additive commutative group `E` (e.g. `ℝ`, `Fin 2 → ℝ`, `Fin 3 → ℝ`). -/
structure PDDOSystem (ι : Type*) [Fintype ι] (m : ℕ) (E : Type*) [AddCommGroup E] where
  pos : ι → E
  vol : ι → ℝ
  weight : ι → ι → ℝ
  basis : Fin m → E → ℝ
  vol_nonneg : ∀ j, 0 ≤ vol j

/-- Reference bond vector `ξ_{ij} = x_j - x_i`. -/
def bond {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i j : ι) : E :=
  sys.pos j - sys.pos i

theorem bond_swap {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i j : ι) :
    bond sys j i = -bond sys i j := by
  unfold bond
  abel

/-- Basis vector `P(ξ_{ij}) ∈ ℝ^m` evaluated at the bond `ξ_{ij}`. -/
def basisVec {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i j : ι) : Fin m → ℝ :=
  fun q => sys.basis q (bond sys i j)

/-- PDDO shape matrix `A_i = ∑_j (w_{ij} V_j) P(ξ_{ij}) P(ξ_{ij})ᵀ` (形状矩阵). -/
def shapeMatrix {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j : ι, (sys.weight i j * sys.vol j) • outerVec (basisVec sys i j) (basisVec sys i j)

theorem shapeMatrix_apply {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (q r : Fin m) :
    shapeMatrix sys i q r =
      ∑ j : ι, sys.weight i j * sys.vol j * sys.basis q (bond sys i j) * sys.basis r (bond sys i j) := by
  unfold shapeMatrix outerVec basisVec
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The PDDO shape matrix `A_i` is symmetric: `A_iᵀ = A_i`. -/
theorem shapeMatrix_symmetric {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) :
    Matrix.transpose (shapeMatrix sys i) = shapeMatrix sys i := by
  ext q r
  simp only [Matrix.transpose_apply, shapeMatrix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Quadratic form of the shape matrix: `vᵀ A_i v = ∑_j w_{ij} V_j (vᵀ P(ξ_{ij}))²`. -/
theorem shapeMatrix_quadForm {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (v : Fin m → ℝ) :
    dotProduct v ((shapeMatrix sys i).mulVec v) =
      ∑ j : ι, sys.weight i j * sys.vol j * (dotProduct v (basisVec sys i j)) ^ 2 := by
  unfold shapeMatrix
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, outerVec_mulVec, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have hcomm : dotProduct (basisVec sys i j) v = dotProduct v (basisVec sys i j) :=
    dotProduct_comm _ _
  rw [hcomm]
  ring

/-- If weights are nonnegative, the shape matrix `A_i` is positive semidefinite. -/
theorem shapeMatrix_quadForm_nonneg {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) (hw : ∀ j, 0 ≤ sys.weight i j) (v : Fin m → ℝ) :
    0 ≤ dotProduct v ((shapeMatrix sys i).mulVec v) := by
  rw [shapeMatrix_quadForm]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw j) (sys.vol_nonneg j)) (sq_nonneg _)

/-- PDDO moment vector `m_i(q) = ∑_j f_j w_{ij} V_j P_q(ξ_{ij})` (矩向量). -/
def momentVector {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (f : ι → ℝ) (i : ι) : Fin m → ℝ :=
  fun q => ∑ j : ι, f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j)

theorem momentVector_apply {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (f : ι → ℝ) (i : ι) (q : Fin m) :
    momentVector sys f i q =
      ∑ j : ι, f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j) := rfl

/-- Explicit invertibility certificate for the shape matrix `A_i` at particle `i`. -/
structure ShapeMatrixCertificate {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι) where
  invMatrix : Matrix (Fin m) (Fin m) ℝ
  left_inverse : invMatrix * shapeMatrix sys i = 1
  right_inverse : shapeMatrix sys i * invMatrix = 1

/-- Because `A_i` is symmetric, its inverse `A_i⁻¹` is also symmetric. -/
theorem ShapeMatrixCertificate.invMatrix_symmetric
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    {sys : PDDOSystem ι m E} {i : ι}
    (cert : ShapeMatrixCertificate sys i) :
    Matrix.transpose cert.invMatrix = cert.invMatrix := by
  have h1 : Matrix.transpose cert.invMatrix * shapeMatrix sys i = 1 := by
    calc
      Matrix.transpose cert.invMatrix * shapeMatrix sys i
          = Matrix.transpose cert.invMatrix * Matrix.transpose (shapeMatrix sys i) := by
            rw [shapeMatrix_symmetric]
      _ = Matrix.transpose (shapeMatrix sys i * cert.invMatrix) := by rw [Matrix.transpose_mul]
      _ = Matrix.transpose (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [cert.right_inverse]
      _ = 1 := Matrix.transpose_one
  calc
    Matrix.transpose cert.invMatrix = Matrix.transpose cert.invMatrix * 1 := by rw [Matrix.mul_one]
    _ = Matrix.transpose cert.invMatrix * (shapeMatrix sys i * cert.invMatrix) := by
      rw [cert.right_inverse]
    _ = (Matrix.transpose cert.invMatrix * shapeMatrix sys i) * cert.invMatrix := by
      rw [Matrix.mul_assoc]
    _ = 1 * cert.invMatrix := by rw [h1]
    _ = cert.invMatrix := by rw [Matrix.one_mul]

/-- PDDO coefficient vector `a_i = A_i⁻¹ b` solving `A_i a_i = b`. -/
def pddoCoeffs {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) : Fin m → ℝ :=
  cert.invMatrix.mulVec b

theorem shapeMatrix_mulVec_pddoCoeffs
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) :
    (shapeMatrix sys i).mulVec (pddoCoeffs sys i cert b) = b := by
  unfold pddoCoeffs
  rw [Matrix.mulVec_mulVec, cert.right_inverse, Matrix.one_mulVec]

/-- PD function `g^b(ξ_{ij}) = (a_iᵀ P(ξ_{ij})) w(i, j)` (PD 函数). -/
def pdFunction {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (j : ι) : ℝ :=
  dotProduct (pddoCoeffs sys i cert b) (basisVec sys i j) * sys.weight i j

/-- Direct PDDO differential operator `D^b f(x_i) = ∑_j f_j g^b(ξ_{ij}) V_j`. -/
def pddoOperator {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ j : ι, f j * pdFunction sys i cert b j * sys.vol j

/-- **PDDO Orthogonality Condition (正交性条件)**:
`∑_j P_r(ξ_{ij}) g^b(ξ_{ij}) V_j = b_r`. -/
theorem pdFunction_orthogonality
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (r : Fin m) :
    ∑ j : ι, sys.basis r (bond sys i j) * pdFunction sys i cert b j * sys.vol j = b r := by
  have hrow : ((shapeMatrix sys i).mulVec (pddoCoeffs sys i cert b)) r = b r := by
    rw [shapeMatrix_mulVec_pddoCoeffs]
  rw [← hrow]
  simp only [Matrix.mulVec, dotProduct, shapeMatrix_apply, pdFunction, basisVec]
  calc
    ∑ j : ι, sys.basis r (bond sys i j) *
        ((∑ q : Fin m, pddoCoeffs sys i cert b q * sys.basis q (bond sys i j)) *
          sys.weight i j) * sys.vol j
        = ∑ j : ι, ∑ q : Fin m,
            (sys.weight i j * sys.vol j * sys.basis r (bond sys i j) *
              sys.basis q (bond sys i j)) * pddoCoeffs sys i cert b q := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
    _ = ∑ q : Fin m, ∑ j : ι,
            (sys.weight i j * sys.vol j * sys.basis r (bond sys i j) *
              sys.basis q (bond sys i j)) * pddoCoeffs sys i cert b q := Finset.sum_comm
    _ = ∑ q : Fin m,
            (∑ j : ι, sys.weight i j * sys.vol j * sys.basis r (bond sys i j) *
              sys.basis q (bond sys i j)) * pddoCoeffs sys i cert b q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]

/-- **Moment-Vector Factorization (矩向量因式分解恒等式)**:
`D^b f(x_i) = bᵀ A_i⁻¹ m_i`.
This decouples the field `f` from the pointwise linear solve `A_i⁻¹`, enabling
FFT-based evaluation of both `A_i` and `m_i`. -/
theorem pddoOperator_eq_moment_form
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ) :
    pddoOperator sys i cert b f =
      dotProduct b (cert.invMatrix.mulVec (momentVector sys f i)) := by
  have h1 : pddoOperator sys i cert b f =
      dotProduct (pddoCoeffs sys i cert b) (momentVector sys f i) := by
    unfold pddoOperator pdFunction momentVector
    simp only [dotProduct, basisVec]
    calc
      ∑ j : ι, f j * ((∑ q : Fin m, pddoCoeffs sys i cert b q * sys.basis q (bond sys i j)) *
          sys.weight i j) * sys.vol j
          = ∑ j : ι, ∑ q : Fin m,
              pddoCoeffs sys i cert b q *
                (f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            ring
      _ = ∑ q : Fin m, ∑ j : ι,
              pddoCoeffs sys i cert b q *
                (f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j)) := Finset.sum_comm
      _ = ∑ q : Fin m, pddoCoeffs sys i cert b q *
              ∑ j : ι, f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
  rw [h1]
  unfold pddoCoeffs
  rw [Matrix.dotProduct_mulVec]
  have hvm : Matrix.vecMul b cert.invMatrix = cert.invMatrix.mulVec b := by
    rw [← Matrix.mulVec_transpose, cert.invMatrix_symmetric]
  rw [hvm]

/-- Linearity of `pddoOperator` under field addition. -/
theorem pddoOperator_add
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f g : ι → ℝ) :
    pddoOperator sys i cert b (fun j => f j + g j) =
      pddoOperator sys i cert b f + pddoOperator sys i cert b g := by
  unfold pddoOperator
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Linearity of `pddoOperator` under scalar multiplication. -/
theorem pddoOperator_smul
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (α : ℝ) (f : ι → ℝ) :
    pddoOperator sys i cert b (fun j => α * f j) =
      α * pddoOperator sys i cert b f := by
  unfold pddoOperator
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Polynomial Exactness / Reproducibility (多项式精确重构)**:
Any linear combination of basis functions `f(x_j) = ∑_r c_r P_r(ξ_{ij})` is differentiated
exactly by the PDDO operator: `D^b f(x_i) = cᵀ b`. -/
theorem pddoOperator_reproduces_basis
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b c : Fin m → ℝ) :
    pddoOperator sys i cert b (fun j => ∑ r : Fin m, c r * sys.basis r (bond sys i j)) =
      dotProduct c b := by
  unfold pddoOperator
  calc
    ∑ j : ι, (∑ r : Fin m, c r * sys.basis r (bond sys i j)) *
        pdFunction sys i cert b j * sys.vol j
        = ∑ j : ι, ∑ r : Fin m,
            c r * (sys.basis r (bond sys i j) * pdFunction sys i cert b j * sys.vol j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
    _ = ∑ r : Fin m, ∑ j : ι,
            c r * (sys.basis r (bond sys i j) * pdFunction sys i cert b j * sys.vol j) :=
          Finset.sum_comm
    _ = ∑ r : Fin m, c r *
            ∑ j : ι, sys.basis r (bond sys i j) * pdFunction sys i cert b j * sys.vol j := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ r : Fin m, c r * b r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pdFunction_orthogonality]
    _ = dotProduct c b := rfl

/-- Evaluating PDDO on a single basis function `P_r(ξ_{ij})` returns `b_r`. -/
theorem pddoOperator_reproduces_single_basis
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (r : Fin m) :
    pddoOperator sys i cert b (fun j => sys.basis r (bond sys i j)) = b r :=
  pdFunction_orthogonality sys i cert b r

end FFTPDDO
end PeriLean
