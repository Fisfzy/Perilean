import PeriLean.FFTPDDO.Stability
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Fourth-Order (Beam / Plate) Explicit Time-Stepping CFL Conditions (四阶梁/板显式时间步 CFL 条件)

This module formalizes CFL stability conditions for explicit central-difference (leapfrog /
Störmer-Verlet) time integration of fourth-order dynamic PDEs such as the 1D Euler-Bernoulli beam
`u_{tt} + κ² D⁴ u = 0` and 2D Kirchhoff-Love plate `u_{tt} + κ² Δ² u = 0`:

1. **Fourth-Order von Neumann CFL Equivalence (`fourthOrder_cfl_iff`)**:
   For real nonnegative fourth-order symbol `σ₄ ≥ 0` (since `(i k)⁴ = k⁴ ≥ 0`),
   `|1 - Δt² κ² σ₄ / 2| ≤ 1 ↔ Δt² κ² σ₄ ≤ 4`.
2. **Unit-Circle Characteristic Roots (`leapfrog_charPoly_roots_norm_one`)**:
   Whenever the amplification parameter `g = 1 - Δt² κ² σ₄ / 2` satisfies `|g| ≤ 1`,
   the complex leapfrog roots `λ = g ± i √(1 - g²)` solve `λ² - 2 g λ + 1 = 0` and have `‖λ‖ = 1`.
3. **Sufficient CFL Bounds from PD Function `ℓ¹`-Norms**:
   - 1D beam (`fourthOrder_cfl_of_pdNorm`)
   - 2D Kirchhoff-Love plate biharmonic operator `Δ² = D_{xxxx} + 2 D_{xxyy} + D_{yyyy}`
     (`plateBiharmonic_cfl_of_pdNorms`)
   - Explicit `Δt = O(δ²)` horizon scaling law (`fourthOrder_cfl_delta_sq_scaling`).
4. **Global Discrete Energy Conservation & Stability for Arbitrary Symmetric PSD Operators**:
   For any symmetric PSD stiffness matrix `L` (including non-periodic, boundary-truncated, and
   damaged 1D beam or 2D plate discretizations) with `vᵀ L v ≤ Λ (v · v)`, the leapfrog
   trajectory `u^{n+2} = 2 u^{n+1} - u^n - Δt² κ² L u^{n+1}` conserves the modified discrete
   energy `E_scaled(u_n, u_{n+1}) = ‖u_{n+1} - u_n‖₂² + Δt² κ² ⟨u_{n+1}, L u_n⟩`
   (`leapfrog_discreteEnergy_conserved`), which stays nonnegative under `Δt² κ² Λ ≤ 4`
   (`leapfrog_discreteEnergy_nonneg_of_cfl`) and uniformly bounds all future discrete velocities
   under strict CFL `Δt² κ² Λ ≤ 4 (1 - θ)` (`leapfrog_velocity_bound_of_cfl`).
   We also prove the Gershgorin / row-sum spectral bound `symm_quadForm_le_rowSum` to obtain
   a matrix-free sufficient global CFL condition (`leapfrog_cfl_of_rowSum`).
-/

/-! ### 1. Spectral / von Neumann CFL Analysis for Fourth-Order Operators -/

/-- **Fourth-Order Central-Difference von Neumann CFL Equivalence**:
For real flexural parameter `κ`, time step `dt`, and real nonnegative fourth-order Fourier symbol
`σ₄ ≥ 0`, the leapfrog amplification parameter `g = 1 - dt² κ² σ₄ / 2` satisfies `|g| ≤ 1`
if and only if `dt² κ² σ₄ ≤ 4`. -/
theorem fourthOrder_cfl_iff (dt κ σ₄ : ℝ) (hσ : 0 ≤ σ₄) :
    |1 - dt ^ 2 * κ ^ 2 * σ₄ / 2| ≤ 1 ↔ dt ^ 2 * κ ^ 2 * σ₄ ≤ 4 := by
  have hnonneg : 0 ≤ dt ^ 2 * κ ^ 2 * σ₄ :=
    mul_nonneg (mul_nonneg (sq_nonneg dt) (sq_nonneg κ)) hσ
  rw [abs_le]
  constructor
  · intro ⟨hlo, _⟩
    linarith
  · intro hbound
    constructor <;> linarith

/-- **Unit-Circle Characteristic Roots under von Neumann Stability**:
If `|g| ≤ 1`, then both complex roots `λ = g ± i √(1 - g²)` of the leapfrog characteristic
equation `λ² - 2 g λ + 1 = 0` satisfy the equation and lie on the unit circle `‖λ‖ = 1`
(zero artificial amplification or dissipation). -/
theorem leapfrog_charPoly_roots_norm_one (g s : ℝ) (hg : |g| ≤ 1) (hs : s = 1 ∨ s = -1) :
    let lam : ℂ := ⟨g, s * Real.sqrt (1 - g ^ 2)⟩
    lam ^ 2 - 2 * (g : ℂ) * lam + 1 = 0 ∧ ‖lam‖ = 1 := by
  have h1g : 0 ≤ 1 - g ^ 2 := by
    have hsq : g ^ 2 ≤ 1 := by
      have habs := abs_le.mp hg
      nlinarith
    linarith
  have hs2 : s ^ 2 = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hsqrt : Real.sqrt (1 - g ^ 2) ^ 2 = 1 - g ^ 2 := Real.sq_sqrt h1g
  constructor
  · apply Complex.ext
    · simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.zero_re,
        Complex.re_ofNat, Complex.im_ofNat]
      have hsq' : Real.sqrt (1 - g * g) * Real.sqrt (1 - g * g) = 1 - g * g := by
        rw [← sq, ← sq]; exact hsqrt
      have hs' : s * s = 1 := by rw [← sq]; exact hs2
      linear_combination (-(s * s)) * hsq' - (1 - g * g) * hs'
    · simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
  · rw [Complex.norm_def, Complex.normSq_apply]
    have hnormSq : g * g + s * Real.sqrt (1 - g ^ 2) * (s * Real.sqrt (1 - g ^ 2)) = 1 := by
      nlinarith
    simp [hnormSq]

/-- **1D Euler-Bernoulli Beam Sufficient CFL Bound from PD Function `ℓ¹`-Norm**:
If the fourth-order PDDO Fourier symbol `σ₄(k)` is real and nonnegative at wavenumber `k`
and `dt² κ² (∑_j |g⁴(ξ_{ij})| V_j) ≤ 4`, then `|1 - dt² κ² Re(σ₄(k)) / 2| ≤ 1`. -/
theorem fourthOrder_cfl_of_pdNorm {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (dt κ k : ℝ)
    (hreal : (fourierSymbol sys i cert b k).im = 0)
    (hnonneg : 0 ≤ (fourierSymbol sys i cert b k).re)
    (hcfl : dt ^ 2 * κ ^ 2 * pdFunctionL1Norm sys i cert b ≤ 4) :
    |1 - dt ^ 2 * κ ^ 2 * (fourierSymbol sys i cert b k).re / 2| ≤ 1 := by
  rw [fourthOrder_cfl_iff dt κ (fourierSymbol sys i cert b k).re hnonneg]
  have hnorm_eq : (fourierSymbol sys i cert b k).re = ‖fourierSymbol sys i cert b k‖ := by
    have hcast : fourierSymbol sys i cert b k = ((fourierSymbol sys i cert b k).re : ℂ) := by
      apply Complex.ext <;> simp [hreal]
    conv_rhs => rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hle : (fourierSymbol sys i cert b k).re ≤ pdFunctionL1Norm sys i cert b := by
    rw [hnorm_eq]
    exact fourierSymbol_norm_le sys i cert b k
  have hmul :
      dt ^ 2 * κ ^ 2 * (fourierSymbol sys i cert b k).re ≤
        dt ^ 2 * κ ^ 2 * pdFunctionL1Norm sys i cert b :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg (sq_nonneg dt) (sq_nonneg κ))
  exact hmul.trans hcfl

/-- **2D Kirchhoff-Love Plate Biharmonic Sufficient CFL Bound**:
For a plate biharmonic symbol `σ_Δ² = σ_{xxxx} + 2 σ_{xxyy} + σ_{yyyy} ≥ 0` whose components are
bounded by their PD function `ℓ¹`-norms `N_{40}, N_{22}, N_{04}`, the condition
`dt² κ² (N_{40} + 2 N_{22} + N_{04}) ≤ 4` guarantees von Neumann stability
`|1 - dt² κ² σ_Δ² / 2| ≤ 1`. -/
theorem plateBiharmonic_cfl_of_pdNorms
    (dt κ σ40 σ22 σ04 N40 N22 N04 : ℝ)
    (hnonneg : 0 ≤ σ40 + 2 * σ22 + σ04)
    (h40 : |σ40| ≤ N40) (h22 : |σ22| ≤ N22) (h04 : |σ04| ≤ N04)
    (hcfl : dt ^ 2 * κ ^ 2 * (N40 + 2 * N22 + N04) ≤ 4) :
    |1 - dt ^ 2 * κ ^ 2 * (σ40 + 2 * σ22 + σ04) / 2| ≤ 1 := by
  rw [fourthOrder_cfl_iff dt κ (σ40 + 2 * σ22 + σ04) hnonneg]
  have hsum : σ40 + 2 * σ22 + σ04 ≤ N40 + 2 * N22 + N04 := by
    have h1 := (abs_le.mp h40).2
    have h2 := (abs_le.mp h22).2
    have h3 := (abs_le.mp h04).2
    linarith
  have hmul :
      dt ^ 2 * κ ^ 2 * (σ40 + 2 * σ22 + σ04) ≤
        dt ^ 2 * κ ^ 2 * (N40 + 2 * N22 + N04) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg dt) (sq_nonneg κ))
  exact hmul.trans hcfl

/-- **Fourth-Order Horizon Scaling Law `Δt = O(δ²)`**:
If the fourth-order PD function `ℓ¹`-norm scales as `pdFunctionL1Norm ≤ C₄ / δ⁴` (`δ > 0, C₄ > 0`),
then any time step `0 ≤ dt ≤ (2 / (κ √C₄)) * δ²` (with `κ > 0`) satisfies the uniform CFL
condition `dt² κ² pdFunctionL1Norm ≤ 4`, establishing the `O(δ²)` parabolic-like time-step
restriction for explicit beam/plate PDDO. -/
theorem fourthOrder_cfl_delta_sq_scaling {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (dt κ δ C₄ : ℝ)
    (hdt : 0 ≤ dt) (hκ : 0 < κ) (hδ : 0 < δ) (hC : 0 < C₄)
    (hnorm : pdFunctionL1Norm sys i cert b ≤ C₄ / δ ^ 4)
    (hstep : dt ≤ (2 / (κ * Real.sqrt C₄)) * δ ^ 2) :
    dt ^ 2 * κ ^ 2 * pdFunctionL1Norm sys i cert b ≤ 4 := by
  have hsqrt_pos : 0 < Real.sqrt C₄ := Real.sqrt_pos.mpr hC
  have hdenom_pos : 0 < κ * Real.sqrt C₄ := mul_pos hκ hsqrt_pos
  have hdt_mul : dt * (κ * Real.sqrt C₄) ≤ 2 * δ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hstep hdenom_pos.le
    have hsimp : (2 / (κ * Real.sqrt C₄)) * δ ^ 2 * (κ * Real.sqrt C₄) = 2 * δ ^ 2 := by
      field_simp [hdenom_pos.ne']
    linarith
  have hsq : (dt * (κ * Real.sqrt C₄)) ^ 2 ≤ (2 * δ ^ 2) ^ 2 := by
    have hnonneg : 0 ≤ dt * (κ * Real.sqrt C₄) := mul_nonneg hdt hdenom_pos.le
    nlinarith
  have hsq_expand : dt ^ 2 * κ ^ 2 * C₄ ≤ 4 * δ ^ 4 := by
    have hsqrt_sq : Real.sqrt C₄ ^ 2 = C₄ := Real.sq_sqrt hC.le
    have hlhs : (dt * (κ * Real.sqrt C₄)) ^ 2 = dt ^ 2 * κ ^ 2 * C₄ := by
      calc (dt * (κ * Real.sqrt C₄)) ^ 2
          = dt ^ 2 * κ ^ 2 * Real.sqrt C₄ ^ 2 := by ring
        _ = dt ^ 2 * κ ^ 2 * C₄ := by rw [hsqrt_sq]
    have hrhs : (2 * δ ^ 2) ^ 2 = 4 * δ ^ 4 := by ring
    linarith
  have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ 4
  have hdiv : dt ^ 2 * κ ^ 2 * (C₄ / δ ^ 4) ≤ 4 := by
    rw [show dt ^ 2 * κ ^ 2 * (C₄ / δ ^ 4) = (dt ^ 2 * κ ^ 2 * C₄) / δ ^ 4 by ring]
    exact (div_le_iff₀ hδ4_pos).mpr hsq_expand
  have hmul : dt ^ 2 * κ ^ 2 * pdFunctionL1Norm sys i cert b ≤ dt ^ 2 * κ ^ 2 * (C₄ / δ ^ 4) :=
    mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sq_nonneg dt) (sq_nonneg κ))
  exact hmul.trans hdiv

/-! ### 2. Global Discrete Energy Conservation & Stability for Arbitrary Symmetric PSD Operators -/

/-- Explicit 2-step leapfrog trajectory for the general autonomous fourth-order system
`u^{n+2} = 2 u^{n+1} - u^n - Δt² κ² L u^{n+1}`. -/
def leapfrogTraj {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (dt κ : ℝ)
    (u0 u1 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => u0
  | 1 => u1
  | n + 2 =>
      let uPrev := leapfrogTraj L dt κ u0 u1 n
      let uCurr := leapfrogTraj L dt κ u0 u1 (n + 1)
      fun i => 2 * uCurr i - uPrev i - dt ^ 2 * κ ^ 2 * (L.mulVec uCurr) i

/-- Scaled modified discrete energy for the leapfrog scheme:
`E_scaled(v, w) = ‖w - v‖₂² + Δt² κ² ⟨w, L v⟩`. -/
def leapfrogScaledEnergy {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (dt κ : ℝ)
    (v w : Fin N → ℝ) : ℝ :=
  dotProduct (w - v) (w - v) + dt ^ 2 * κ ^ 2 * dotProduct w (L.mulVec v)

/-- Helper: symmetry of the bilinear form `⟨x, L y⟩ = ⟨y, L x⟩` when `Lᵀ = L`. -/
theorem symm_dotProduct_mulVec {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Matrix.transpose L = L) (x y : Fin N → ℝ) :
    dotProduct x (L.mulVec y) = dotProduct y (L.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL, dotProduct_comm]

/-- **Exact Discrete Energy Conservation (蛙跳格式离散能量精确守恒)**:
For any symmetric spatial operator `L` (e.g., symmetric PDDO beam `D⁴` or plate `Δ²` matrix),
`leapfrogScaledEnergy L dt κ (u n) (u (n + 1))` is conserved identically at every time step. -/
theorem leapfrog_discreteEnergy_step {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (dt κ : ℝ) (u0 u1 : Fin N → ℝ) (n : ℕ) :
    leapfrogScaledEnergy L dt κ
        (leapfrogTraj L dt κ u0 u1 (n + 1)) (leapfrogTraj L dt κ u0 u1 (n + 2)) =
      leapfrogScaledEnergy L dt κ
        (leapfrogTraj L dt κ u0 u1 n) (leapfrogTraj L dt κ u0 u1 (n + 1)) := by
  set uPrev := leapfrogTraj L dt κ u0 u1 n
  set uCurr := leapfrogTraj L dt κ u0 u1 (n + 1)
  set uNext := leapfrogTraj L dt κ u0 u1 (n + 2)
  have hrec : ∀ i, uNext i - 2 * uCurr i + uPrev i = -(dt ^ 2 * κ ^ 2 * (L.mulVec uCurr) i) := by
    intro i
    change (2 * uCurr i - uPrev i - dt ^ 2 * κ ^ 2 * (L.mulVec uCurr) i) -
      2 * uCurr i + uPrev i = _
    ring
  have hsym : dotProduct uCurr (L.mulVec uPrev) = dotProduct uPrev (L.mulVec uCurr) :=
    symm_dotProduct_mulVec hL uCurr uPrev
  unfold leapfrogScaledEnergy
  rw [hsym]
  have hdiff :
      (dotProduct (uNext - uCurr) (uNext - uCurr) - dotProduct (uCurr - uPrev) (uCurr - uPrev)) +
        dt ^ 2 * κ ^ 2 * (dotProduct uNext (L.mulVec uCurr) - dotProduct uPrev (L.mulVec uCurr)) = 0 := by
    simp only [dotProduct, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := hrec i
    linear_combination (uNext i - uPrev i) * hi
  linarith

/-- Induction corollary: discrete energy at step `n` equals the initial discrete energy. -/
theorem leapfrog_discreteEnergy_conserved {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (dt κ : ℝ) (u0 u1 : Fin N → ℝ) (n : ℕ) :
    leapfrogScaledEnergy L dt κ
        (leapfrogTraj L dt κ u0 u1 n) (leapfrogTraj L dt κ u0 u1 (n + 1)) =
      leapfrogScaledEnergy L dt κ u0 u1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [leapfrog_discreteEnergy_step L hL dt κ u0 u1 n, ih]

/-- **Parallelogram Identity for Modified Discrete Energy**:
`E_scaled(v, w) = ‖w - v‖₂² - (Δt² κ² / 4) ⟨w - v, L(w - v)⟩ + (Δt² κ² / 4) ⟨w + v, L(w + v)⟩`. -/
theorem leapfrogScaledEnergy_parallelogram {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (dt κ : ℝ) (v w : Fin N → ℝ) :
    leapfrogScaledEnergy L dt κ v w =
      dotProduct (w - v) (w - v) -
        (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w - v) (L.mulVec (w - v)) +
        (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w + v) (L.mulVec (w + v)) := by
  have hsym : dotProduct v (L.mulVec w) = dotProduct w (L.mulVec v) :=
    symm_dotProduct_mulVec hL v w
  have hplus : dotProduct (w + v) (L.mulVec (w + v)) =
      dotProduct w (L.mulVec w) + 2 * dotProduct w (L.mulVec v) + dotProduct v (L.mulVec v) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    ring
  have hminus : dotProduct (w - v) (L.mulVec (w - v)) =
      dotProduct w (L.mulVec w) - 2 * dotProduct w (L.mulVec v) + dotProduct v (L.mulVec v) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
    ring
  unfold leapfrogScaledEnergy
  rw [hplus, hminus]
  ring

/-- **Global Discrete Energy Positivity under CFL (`Δt² κ² Λ ≤ 4`)**:
If `L` is symmetric PSD with `vᵀ L v ≤ Λ (v · v)` and `dt² κ² Λ ≤ 4`, then the conserved
discrete energy is nonnegative at every time step. -/
theorem leapfrog_discreteEnergy_nonneg_of_cfl {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (hpsd : ∀ x, 0 ≤ dotProduct x (L.mulVec x))
    (Λ : ℝ) (hspec : ∀ x, dotProduct x (L.mulVec x) ≤ Λ * dotProduct x x)
    (dt κ : ℝ) (hcfl : dt ^ 2 * κ ^ 2 * Λ ≤ 4) (v w : Fin N → ℝ) :
    0 ≤ leapfrogScaledEnergy L dt κ v w := by
  rw [leapfrogScaledEnergy_parallelogram L hL dt κ v w]
  have hdv_nonneg : 0 ≤ dotProduct (w - v) (w - v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hdtκ : 0 ≤ dt ^ 2 * κ ^ 2 / 4 := by
    have : 0 ≤ dt ^ 2 * κ ^ 2 := mul_nonneg (sq_nonneg dt) (sq_nonneg κ)
    linarith
  have hpot : 0 ≤ (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w + v) (L.mulVec (w + v)) :=
    mul_nonneg hdtκ (hpsd (w + v))
  have hkin : (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w - v) (L.mulVec (w - v)) ≤
      dotProduct (w - v) (w - v) := by
    have h1 : (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w - v) (L.mulVec (w - v)) ≤
        (dt ^ 2 * κ ^ 2 / 4) * (Λ * dotProduct (w - v) (w - v)) :=
      mul_le_mul_of_nonneg_left (hspec (w - v)) hdtκ
    have h2 : (dt ^ 2 * κ ^ 2 / 4) * Λ ≤ 1 := by linarith
    have h3 : (dt ^ 2 * κ ^ 2 / 4) * (Λ * dotProduct (w - v) (w - v)) ≤
        1 * dotProduct (w - v) (w - v) := by
      have : (dt ^ 2 * κ ^ 2 / 4) * (Λ * dotProduct (w - v) (w - v)) =
          ((dt ^ 2 * κ ^ 2 / 4) * Λ) * dotProduct (w - v) (w - v) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h2 hdv_nonneg
    linarith
  linarith

/-- **Uniform Velocity Stability Bound under Strict CFL (`Δt² κ² Λ ≤ 4 (1 - θ)`)**:
Under the strict CFL margin `dt² κ² Λ ≤ 4 (1 - θ)` (`θ > 0`), the squared discrete velocity
`‖u^{n+1} - u^n‖₂²` is uniformly bounded for all `n : ℕ` by `E_scaled(u0, u1) / θ`. -/
theorem leapfrog_velocity_bound_of_cfl {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (hpsd : ∀ x, 0 ≤ dotProduct x (L.mulVec x))
    (Λ : ℝ) (hspec : ∀ x, dotProduct x (L.mulVec x) ≤ Λ * dotProduct x x)
    (dt κ θ : ℝ) (hcfl : dt ^ 2 * κ ^ 2 * Λ ≤ 4 * (1 - θ))
    (u0 u1 : Fin N → ℝ) (n : ℕ) :
    θ * dotProduct (leapfrogTraj L dt κ u0 u1 (n + 1) - leapfrogTraj L dt κ u0 u1 n)
          (leapfrogTraj L dt κ u0 u1 (n + 1) - leapfrogTraj L dt κ u0 u1 n) ≤
      leapfrogScaledEnergy L dt κ u0 u1 := by
  rw [← leapfrog_discreteEnergy_conserved L hL dt κ u0 u1 n]
  set v := leapfrogTraj L dt κ u0 u1 n
  set w := leapfrogTraj L dt κ u0 u1 (n + 1)
  rw [leapfrogScaledEnergy_parallelogram L hL dt κ v w]
  have hdv_nonneg : 0 ≤ dotProduct (w - v) (w - v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hdtκ : 0 ≤ dt ^ 2 * κ ^ 2 / 4 := by
    have : 0 ≤ dt ^ 2 * κ ^ 2 := mul_nonneg (sq_nonneg dt) (sq_nonneg κ)
    linarith
  have hpot : 0 ≤ (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w + v) (L.mulVec (w + v)) :=
    mul_nonneg hdtκ (hpsd (w + v))
  have h1 : (dt ^ 2 * κ ^ 2 / 4) * dotProduct (w - v) (L.mulVec (w - v)) ≤
      (dt ^ 2 * κ ^ 2 / 4) * (Λ * dotProduct (w - v) (w - v)) :=
    mul_le_mul_of_nonneg_left (hspec (w - v)) hdtκ
  have h2 : (dt ^ 2 * κ ^ 2 / 4) * Λ ≤ 1 - θ := by linarith
  have h3 : (dt ^ 2 * κ ^ 2 / 4) * (Λ * dotProduct (w - v) (w - v)) ≤
      (1 - θ) * dotProduct (w - v) (w - v) := by
    have : (dt ^ 2 * κ ^ 2 / 4) * (Λ * dotProduct (w - v) (w - v)) =
        ((dt ^ 2 * κ ^ 2 / 4) * Λ) * dotProduct (w - v) (w - v) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 hdv_nonneg
  linarith

/-- **Gershgorin / Row-Sum Spectral Upper Bound for Symmetric Matrices**:
If `L` is symmetric and every row satisfies `∑_j |L_{ij}| ≤ R`, then `xᵀ L x ≤ R (x · x)`. -/
theorem symm_quadForm_le_rowSum {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (R : ℝ) (hR : ∀ i : Fin N, ∑ j : Fin N, |L i j| ≤ R) (x : Fin N → ℝ) :
    dotProduct x (L.mulVec x) ≤ R * dotProduct x x := by
  have hsym_ij : ∀ i j, L j i = L i j := fun i j => congrFun (congrFun hL i) j
  have h1 : dotProduct x (L.mulVec x) ≤
      ∑ i : Fin N, ∑ j : Fin N, |L i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
    simp only [dotProduct, Matrix.mulVec]
    calc ∑ i : Fin N, x i * ∑ j : Fin N, L i j * x j
        = ∑ i : Fin N, ∑ j : Fin N, L i j * (x i * x j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, |L i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hxy : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
          have hprod : L i j * (x i * x j) ≤ |L i j * (x i * x j)| := le_abs_self _
          rw [abs_mul] at hprod
          exact hprod.trans (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
  have h2 : ∑ i : Fin N, ∑ j : Fin N, |L i j| * ((x i ^ 2 + x j ^ 2) / 2) =
      ∑ i : Fin N, (∑ j : Fin N, |L i j|) * x i ^ 2 := by
    have hsplit :
        ∑ i : Fin N, ∑ j : Fin N, |L i j| * ((x i ^ 2 + x j ^ 2) / 2) =
          (∑ i : Fin N, ∑ j : Fin N, |L i j| * (x i ^ 2 / 2)) +
          (∑ i : Fin N, ∑ j : Fin N, |L i j| * (x j ^ 2 / 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit]
    have hswap :
        ∑ i : Fin N, ∑ j : Fin N, |L i j| * (x j ^ 2 / 2) =
          ∑ i : Fin N, ∑ j : Fin N, |L i j| * (x i ^ 2 / 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym_ij i j]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : ∑ i : Fin N, (∑ j : Fin N, |L i j|) * x i ^ 2 ≤ R * dotProduct x x := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : x i * x i = x i ^ 2 := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (hR i) (sq_nonneg (x i))
  exact h1.trans (h2.le.trans h3)

/-- **Matrix-Free Sufficient Global CFL Condition from PD Row-Sum Norm**:
For any symmetric PSD fourth-order PDDO discretization `L` with row sums bounded by `R`,
`dt² κ² R ≤ 4 (1 - θ)` guarantees uniform boundedness of the leapfrog trajectory for all `n`. -/
theorem leapfrog_cfl_of_rowSum {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL : Matrix.transpose L = L)
    (hpsd : ∀ x, 0 ≤ dotProduct x (L.mulVec x))
    (R : ℝ) (hR : ∀ i : Fin N, ∑ j : Fin N, |L i j| ≤ R)
    (dt κ θ : ℝ) (hcfl : dt ^ 2 * κ ^ 2 * R ≤ 4 * (1 - θ))
    (u0 u1 : Fin N → ℝ) (n : ℕ) :
    θ * dotProduct (leapfrogTraj L dt κ u0 u1 (n + 1) - leapfrogTraj L dt κ u0 u1 n)
          (leapfrogTraj L dt κ u0 u1 (n + 1) - leapfrogTraj L dt κ u0 u1 n) ≤
      leapfrogScaledEnergy L dt κ u0 u1 :=
  leapfrog_velocity_bound_of_cfl L hL hpsd R (symm_quadForm_le_rowSum L hL R hR) dt κ θ hcfl u0 u1 n

end FFTPDDO
end PeriLean
