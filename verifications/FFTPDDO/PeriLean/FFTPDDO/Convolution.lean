import PeriLean.FFTPDDO.Basic
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Truncated-Family Convolution Equivalence (截断边界族的域指示函数卷积等价性)

This module formalizes the core reformulation of PDDO on a uniform background grid
represented by a finite additive commutative group `G` (e.g., `ZMod n` in 1D,
`ZMod nx × ZMod ny` in 2D):
- Domain indicator `χ : G → ℝ` absorbs arbitrary domain geometry and truncated boundary
  families `H_i = Ω ∩ (x_i + B_δ)` without changing the translation-invariant kernels.
- Moment vector components `m_i(q) = (K_q^~ * (χ · f))_i`.
- Shape matrix entries `A_i(q, r) = (K_{q,r}^~ * χ)_i`.
- For 1D monomial bases `P_q(ξ) = ξ^q`, `K_{q,r}(ξ) = K_{q+r}(ξ)` yields Hankel structure
  and reduces the number of shape-matrix convolutions from `m²` to `2m - 1`.
-/

/-- Spatial reflection `K^~(ξ) = K(-ξ)` on a group `G`. -/
def reflect {G : Type*} [AddCommGroup G] (K : G → ℝ) : G → ℝ :=
  fun ξ => K (-ξ)

/-- Discrete circular convolution `(K * g)(i) = ∑_j K(i - j) g(j)`. -/
def discreteConv {G : Type*} [Fintype G] [AddCommGroup G] (K g : G → ℝ) (i : G) : ℝ :=
  ∑ j : G, K (i - j) * g j

/-- Discrete circular correlation `(K ⋆ g)(i) = ∑_j K(j - i) g(j)`. -/
def discreteCorr {G : Type*} [Fintype G] [AddCommGroup G] (K g : G → ℝ) (i : G) : ℝ :=
  ∑ j : G, K (j - i) * g j

/-- Correlation with `K` equals convolution with reflected kernel `reflect K`. -/
theorem discreteCorr_eq_conv_reflect {G : Type*} [Fintype G] [AddCommGroup G]
    (K g : G → ℝ) (i : G) :
    discreteCorr K g i = discreteConv (reflect K) g i := by
  unfold discreteCorr discreteConv reflect
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : -(i - j) = j - i := by abel
  rw [h]

/-- Commutativity of discrete circular convolution: `K * g = g * K`. -/
theorem discreteConv_comm {G : Type*} [Fintype G] [AddCommGroup G]
    (K g : G → ℝ) (i : G) :
    discreteConv K g i = discreteConv g K i := by
  unfold discreteConv
  refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_
  simp only [Equiv.subLeft_apply]
  have h : i - (i - j) = j := by abel
  rw [h, mul_comm]

/-- A uniform background-grid PDDO system with domain indicator `χ` and
translation-invariant weight kernel `kernelWeight`. -/
structure GridPDDOSystem (G : Type*) [Fintype G] [AddCommGroup G] (m : ℕ) where
  chi : G → ℝ
  chi_nonneg : ∀ j, 0 ≤ chi j
  kernelWeight : G → ℝ
  basis : Fin m → G → ℝ

/-- Embed a `GridPDDOSystem` as a general `PDDOSystem` with `vol := chi` and
`weight i j := kernelWeight (j - i)`. -/
def GridPDDOSystem.toPDDOSystem {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) : PDDOSystem G m G where
  pos := id
  vol := gsys.chi
  weight := fun i j => gsys.kernelWeight (j - i)
  basis := gsys.basis
  vol_nonneg := gsys.chi_nonneg

/-- Moment kernel `K_q(ξ) = P_q(ξ) w(ξ)`. -/
def momentKernel {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (q : Fin m) : G → ℝ :=
  fun ξ => gsys.basis q ξ * gsys.kernelWeight ξ

/-- Shape-matrix kernel `K_{q,r}(ξ) = P_q(ξ) P_r(ξ) w(ξ)`. -/
def shapeKernel {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (q r : Fin m) : G → ℝ :=
  fun ξ => gsys.basis q ξ * gsys.basis r ξ * gsys.kernelWeight ξ

/-- **Moment-Vector Convolution Identity**:
`m_i(q) = (K_q ⋆ (χ · f))_i = (K_q^~ * (χ · f))_i`. -/
theorem grid_momentVector_eq_corr {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (f : G → ℝ) (i : G) (q : Fin m) :
    momentVector gsys.toPDDOSystem f i q =
      discreteCorr (momentKernel gsys q) (fun j => gsys.chi j * f j) i := by
  unfold momentVector discreteCorr momentKernel GridPDDOSystem.toPDDOSystem bond
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [id_eq]
  ring

theorem grid_momentVector_eq_conv {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (f : G → ℝ) (i : G) (q : Fin m) :
    momentVector gsys.toPDDOSystem f i q =
      discreteConv (reflect (momentKernel gsys q)) (fun j => gsys.chi j * f j) i := by
  rw [grid_momentVector_eq_corr, discreteCorr_eq_conv_reflect]

/-- **Shape-Matrix Convolution Identity**:
`A_i(q, r) = (K_{q,r} ⋆ χ)_i = (K_{q,r}^~ * χ)_i`. -/
theorem grid_shapeMatrix_eq_corr {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G) (q r : Fin m) :
    shapeMatrix gsys.toPDDOSystem i q r =
      discreteCorr (shapeKernel gsys q r) gsys.chi i := by
  rw [shapeMatrix_apply]
  unfold discreteCorr shapeKernel GridPDDOSystem.toPDDOSystem bond
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [id_eq]
  ring

theorem grid_shapeMatrix_eq_conv {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G) (q r : Fin m) :
    shapeMatrix gsys.toPDDOSystem i q r =
      discreteConv (reflect (shapeKernel gsys q r)) gsys.chi i := by
  rw [grid_shapeMatrix_eq_corr, discreteCorr_eq_conv_reflect]

/-- **Truncated-Family Equivalence (截断族与全局域指示函数求和等价)**:
Restricting a summation to the truncated boundary family `H_i = {j ∈ Ω | j - i ∈ B}`
gives the exact same result as summing over the entire background grid `G` with domain
indicator `χ(j) = if j ∈ Ω then V_j else 0` and kernel supported in `B`. -/
theorem truncated_family_sum_eq_full_grid {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (domain horizon : Finset G)
    (vol : G → ℝ) (K g : G → ℝ)
    (hsupport : ∀ ξ, ξ ∉ horizon → K ξ = 0)
    (i : G) :
    ∑ j ∈ domain.filter (fun j => j - i ∈ horizon), K (j - i) * vol j * g j =
      discreteCorr K (fun j => (if j ∈ domain then vol j else 0) * g j) i := by
  unfold discreteCorr
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ domain ∧ j - i ∈ horizon)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j => ¬(j ∈ domain ∧ j - i ∈ horizon)),
        K (j - i) * ((if j ∈ domain then vol j else 0) * g j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj
    by_cases hdom : j ∈ domain
    · have hnotH : j - i ∉ horizon := hj hdom
      rw [hsupport (j - i) hnotH, zero_mul]
    · simp [hdom]
  rw [hzero, add_zero]
  have hset : Finset.univ.filter (fun j => j ∈ domain ∧ j - i ∈ horizon) =
      domain.filter (fun j => j - i ∈ horizon) := by
    ext j
    simp
  rw [hset]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hdom : j ∈ domain := (Finset.mem_filter.mp hj).1
  simp only [hdom, ↓reduceIte]
  ring

/-- **1D Monomial Hankel Reduction**:
For 1D monomial basis `P_q(ξ) = (coord ξ)^q`, the shape-matrix kernel depends only on
`q + r`: `K_{q,r}(ξ) = (coord ξ)^(q + r) w(ξ)`, reducing `m²` kernels to `2m - 1`. -/
def monomialKernel {G : Type*} (coord : G → ℝ) (w : G → ℝ) (s : ℕ) : G → ℝ :=
  fun ξ => (coord ξ) ^ s * w ξ

theorem monomial_shapeKernel_eq_add {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (coord : G → ℝ)
    (hbasis : ∀ q : Fin m, ∀ ξ : G, gsys.basis q ξ = (coord ξ) ^ q.val)
    (q r : Fin m) :
    shapeKernel gsys q r = monomialKernel coord gsys.kernelWeight (q.val + r.val) := by
  funext ξ
  unfold shapeKernel monomialKernel
  rw [hbasis q ξ, hbasis r ξ, pow_add]

/-- Consequence: under a 1D monomial basis, `A_i(q, r)` is a Hankel matrix whose entries
are convolutions of `χ` with `K_{q+r}^~`. -/
theorem monomial_shapeMatrix_hankel {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (coord : G → ℝ)
    (hbasis : ∀ q : Fin m, ∀ ξ : G, gsys.basis q ξ = (coord ξ) ^ q.val)
    (i : G) (q r : Fin m) :
    shapeMatrix gsys.toPDDOSystem i q r =
      discreteConv (reflect (monomialKernel coord gsys.kernelWeight (q.val + r.val))) gsys.chi i := by
  rw [grid_shapeMatrix_eq_conv, monomial_shapeKernel_eq_add gsys coord hbasis q r]

/-- **Convolution-Form PDDO Equivalence**:
Evaluating `D^b f(x_i)` on a uniform grid with truncated boundary families is algebraically
identical to applying `bᵀ A_i⁻¹` to the convolution-evaluated moment vector `m_i`. -/
theorem grid_pddoOperator_eq_conv_form {G : Type*} [Fintype G] [AddCommGroup G] {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : G → ℝ) :
    pddoOperator gsys.toPDDOSystem i cert b f =
      dotProduct b
        (cert.invMatrix.mulVec
          (fun q => discreteConv (reflect (momentKernel gsys q)) (fun j => gsys.chi j * f j) i)) := by
  rw [pddoOperator_eq_moment_form]
  congr 2
  funext q
  exact grid_momentVector_eq_conv gsys f i q

end FFTPDDO
end PeriLean
