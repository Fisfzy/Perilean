import PeriLean.PDCZM.ScalarLaw
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace PeriLean
namespace PDCZM

/-!
# Nonlocal Bond Kinematics, Initiation Surfaces, Peak Overshoot & Contact (第 2.2 节与 A1, A2)

This module formalizes:
1. Nonlocal bond metric matrix `M(β)` for `0 < β < 1`, quadratic form
   `h²(g_i, g_j) = s² + β r² = zᵀ M z`, symmetry, positive definiteness,
   and exact eigenpairs `(1/2, (1, 1))` and `(β/2, (1, -1))`.
2. **Task A1**:
   - Proportional path scaling factor `c_λ` and monotonic chain `λ ≤ c_λ ≤ 1` (`eq. A1-4`),
     with strict inequality for `λ < 1` and event ordering `a ≤ a / c_λ ≤ a / λ`.
   - Exact algebraic counterexample refuting the claim `p_i / A_i ≤ N` on non-uniform fields:
     in T1 single-end opening (`λ = 0`, `β = 1/2`), `p_i(a / c) > 10 = N` (`eq. A1-7`).
   - Secondary opening stiffness `k_j^+(X) = K_n (w_{jj} + w_{ij} c² (1 - D(c X)))` (`eq. A1-8`),
     exact decomposition into intact elastic coupling `Δk_coup = K_n w_{ij} (1 - β) / 4` (`eq. A1-9`)
     and historical degradation `Δk_hist(X) = K_n w_{ij} c² D(c X)` (`eq. A1-10`),
     plus T1 exact values at `X = 0` (`875`) and `X = 0.17` (`500`).
3. **Task A2**:
   - Common rigid-body translation & small rotation invariance: co-located opening
     `g_i = u_z^+(x_i, y_i) - u_z^-(x_i, y_i) = 0` gives zero bond opening, zero force,
     zero damage, and zero work (`eq. A2-3`).
   - Refutation of cross-point displacement difference `u_z^+(x_j) - u_z^-(x_i)`:
     in T2 common small rotation (`θ = 0.005`, `Δx = 3`), it yields `0.015 > a = 0.01`
     and spurious damage `D(0.015) = 10/27 > 0`.
   - Exact unilateral contact KKT complementarity (`p_j - F_j - P_j = 0`, `g_j ≥ 0`, `P_j ≥ 0`,
     `g_j P_j = 0`), T2 closed-end cohesive force `p_j = 1`, detachment threshold `F_crit = 1`,
     non-uniqueness of `(P_j, R_sup)` under coincident fixed support, and penalty-contact
     spontaneous penetration `g_j = -0.0005` with slope jump `2000 ≠ 875`.
-/

/-- 2×2 nonlocal bond metric matrix `M(β) = 1/4 * [[1+β, 1-β], [1-β, 1+β]]`. -/
noncomputable def metricMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then (1 + β) / 4 else (1 - β) / 4

theorem metricMatrix_transpose (β : ℝ) :
    Matrix.transpose (metricMatrix β) = metricMatrix β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricMatrix]

/-- Squared scalar bond opening `h²(g_i, g_j) = s² + β r²` with
`s = (g_i + g_j)/2` and `r = (g_j - g_i)/2` (eq. A1-1). -/
noncomputable def bondOpeningSq (β g_i g_j : ℝ) : ℝ :=
  ((g_i + g_j) / 2) ^ 2 + β * ((g_j - g_i) / 2) ^ 2

/-- Scalar bond opening `h(g_i, g_j) = √(s² + β r²)`. -/
noncomputable def bondOpening (β g_i g_j : ℝ) : ℝ :=
  Real.sqrt (bondOpeningSq β g_i g_j)

theorem bondOpeningSq_eq_expanded (β g_i g_j : ℝ) :
    bondOpeningSq β g_i g_j =
      (1 + β) / 4 * (g_i ^ 2 + g_j ^ 2) + (1 - β) / 2 * (g_i * g_j) := by
  unfold bondOpeningSq
  ring

theorem bondOpeningSq_eq_quadForm (β g_i g_j : ℝ) :
    let z : Fin 2 → ℝ := ![g_i, g_j]
    dotProduct z ((metricMatrix β).mulVec z) = bondOpeningSq β g_i g_j := by
  simp only [dotProduct, Matrix.mulVec, metricMatrix, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, bondOpeningSq]
  norm_num
  ring

theorem bondOpeningSq_nonneg {β : ℝ} (hβ : 0 < β) (g_i g_j : ℝ) :
    0 ≤ bondOpeningSq β g_i g_j := by
  unfold bondOpeningSq
  positivity

/-- Strict positive definiteness of `M(β)` for `0 < β`:
`h²(g_i, g_j) > 0` whenever `(g_i, g_j) ≠ (0, 0)`. -/
theorem bondOpeningSq_pos_of_ne_zero {β : ℝ} (hβ : 0 < β) {g_i g_j : ℝ}
    (hne : g_i ≠ 0 ∨ g_j ≠ 0) : 0 < bondOpeningSq β g_i g_j := by
  unfold bondOpeningSq
  by_contra hle
  push Not at hle
  have hs : 0 ≤ ((g_i + g_j) / 2) ^ 2 := sq_nonneg _
  have hr : 0 ≤ β * ((g_j - g_i) / 2) ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have hs0 : ((g_i + g_j) / 2) ^ 2 = 0 := by linarith
  have hr0 : β * ((g_j - g_i) / 2) ^ 2 = 0 := by linarith
  have h1 : g_i + g_j = 0 := by
    have := sq_eq_zero_iff.mp hs0
    linarith
  have h2 : g_j - g_i = 0 := by
    have := (mul_eq_zero.mp hr0).resolve_left hβ.ne'
    have := sq_eq_zero_iff.mp this
    linarith
  rcases hne with hi | hj
  · exact hi (by linarith)
  · exact hj (by linarith)

theorem bondOpening_nonneg (β g_i g_j : ℝ) : 0 ≤ bondOpening β g_i g_j :=
  Real.sqrt_nonneg _

theorem bondOpening_sq {β : ℝ} (hβ : 0 < β) (g_i g_j : ℝ) :
    (bondOpening β g_i g_j) ^ 2 = bondOpeningSq β g_i g_j :=
  Real.sq_sqrt (bondOpeningSq_nonneg hβ g_i g_j)

theorem bondOpening_swap (β g_i g_j : ℝ) :
    bondOpening β g_j g_i = bondOpening β g_i g_j := by
  unfold bondOpening bondOpeningSq
  congr 1
  ring

theorem bondOpening_uniform {β : ℝ} (g : ℝ) (hg : 0 ≤ g) :
    bondOpening β g g = g := by
  unfold bondOpening bondOpeningSq
  have h : ((g + g) / 2) ^ 2 + β * ((g - g) / 2) ^ 2 = g ^ 2 := by ring
  rw [h, Real.sqrt_sq hg]

/-- Eigenpair 1 of `M(β)`: `M(β) (1, 1)ᵀ = (1/2) (1, 1)ᵀ`. -/
theorem metricMatrix_eigen_uniform (β : ℝ) :
    (metricMatrix β).mulVec ![1, 1] = (1 / 2 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, metricMatrix, Fin.sum_univ_two] <;> ring

/-- Eigenpair 2 of `M(β)`: `M(β) (1, -1)ᵀ = (β/2) (1, -1)ᵀ`. -/
theorem metricMatrix_eigen_antisym (β : ℝ) :
    (metricMatrix β).mulVec ![1, -1] = (β / 2 : ℝ) • ![1, -1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, metricMatrix, Fin.sum_univ_two] <;> ring

/-! ### Task A1: Proportional Path Ordering, Peak Overshoot & Secondary Opening Stiffness -/

/-- Squared proportional-path scaling factor `c_λ²` along `g_i = x, g_j = λ x` (eq. A1-3). -/
noncomputable def propFactorSq (β lam : ℝ) : ℝ :=
  ((1 + β) * (1 + lam ^ 2) + 2 * (1 - β) * lam) / 4

/-- Proportional-path scaling factor `c_λ = √(c_λ²)`. -/
noncomputable def propFactor (β lam : ℝ) : ℝ :=
  Real.sqrt (propFactorSq β lam)

theorem bondOpeningSq_proportional (β lam x : ℝ) :
    bondOpeningSq β x (lam * x) = propFactorSq β lam * x ^ 2 := by
  unfold bondOpeningSq propFactorSq
  ring

theorem bondOpening_proportional {β : ℝ} (hβ : 0 < β) {lam x : ℝ} (hx : 0 ≤ x) :
    bondOpening β x (lam * x) = propFactor β lam * x := by
  unfold bondOpening propFactor
  rw [bondOpeningSq_proportional]
  have hnn : 0 ≤ propFactorSq β lam := by
    have h := bondOpeningSq_nonneg hβ 1 (lam * 1)
    rw [bondOpeningSq_proportional] at h
    linarith
  rw [Real.sqrt_mul hnn, Real.sqrt_sq hx]

/-- **Monotonic chain `λ ≤ c_λ ≤ 1` for `λ ∈ [0, 1]` and `0 < β < 1` (eq. A1-4)**. -/
theorem propFactor_bounds {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam ≤ propFactor β lam ∧ propFactor β lam ≤ 1 := by
  unfold propFactor
  have h1 : lam ^ 2 ≤ propFactorSq β lam := by
    have hdiff : propFactorSq β lam - lam ^ 2 =
        (1 + β) / 4 * ((1 - lam) * (1 + lam)) + (1 - β) / 2 * lam * (1 - lam) := by
      unfold propFactorSq; ring
    have hpos : 0 ≤ (1 + β) / 4 * ((1 - lam) * (1 + lam)) + (1 - β) / 2 * lam * (1 - lam) := by
      have : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      have : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
      positivity
    linarith
  have h2 : propFactorSq β lam ≤ 1 := by
    have hdiff : 1 - propFactorSq β lam =
        (1 + β) / 4 * ((1 - lam) * (1 + lam)) + (1 - β) / 2 * (1 - lam) := by
      unfold propFactorSq; ring
    have hpos : 0 ≤ (1 + β) / 4 * ((1 - lam) * (1 + lam)) + (1 - β) / 2 * (1 - lam) := by
      have : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      have : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
      positivity
    linarith
  constructor
  · calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam0).symm
      _ ≤ Real.sqrt (propFactorSq β lam) := Real.sqrt_le_sqrt h1
  · calc Real.sqrt (propFactorSq β lam) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h2
      _ = 1 := Real.sqrt_one

/-- Strict ordering `λ < c_λ < 1` when `0 ≤ λ < 1` and `0 < β < 1`. -/
theorem propFactor_strict_bounds {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    lam < propFactor β lam ∧ propFactor β lam < 1 := by
  unfold propFactor
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1p : 0 < 1 + lam := by linarith
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have h1pb : 0 < 1 + β := by linarith
  have h1 : lam ^ 2 < propFactorSq β lam := by
    have hdiff : propFactorSq β lam - lam ^ 2 =
        (1 + β) / 4 * ((1 - lam) * (1 + lam)) + (1 - β) / 2 * lam * (1 - lam) := by
      unfold propFactorSq; ring
    have ht1 : 0 < (1 + β) / 4 * ((1 - lam) * (1 + lam)) := by positivity
    have ht2 : 0 ≤ (1 - β) / 2 * lam * (1 - lam) := by positivity
    linarith
  have h2 : propFactorSq β lam < 1 := by
    have hdiff : 1 - propFactorSq β lam =
        (1 + β) / 4 * ((1 - lam) * (1 + lam)) + (1 - β) / 2 * (1 - lam) := by
      unfold propFactorSq; ring
    have ht1 : 0 < (1 + β) / 4 * ((1 - lam) * (1 + lam)) := by positivity
    have ht2 : 0 < (1 - β) / 2 * (1 - lam) := by positivity
    linarith
  have hnn : 0 ≤ propFactorSq β lam := le_trans (sq_nonneg lam) h1.le
  constructor
  · calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam0).symm
      _ < Real.sqrt (propFactorSq β lam) := Real.sqrt_lt_sqrt (sq_nonneg lam) h1
  · calc Real.sqrt (propFactorSq β lam) < Real.sqrt 1 := Real.sqrt_lt_sqrt hnn h2
      _ = 1 := Real.sqrt_one

/-- Initiation ordering along proportional path: `a ≤ a / c_λ ≤ a / λ` for `0 < λ ≤ 1`. -/
theorem proportional_initiation_order (p : BilinearParams) {β lam : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    p.a ≤ p.a / propFactor β lam ∧ p.a / propFactor β lam ≤ p.a / lam := by
  have ⟨hl, hu⟩ := propFactor_bounds hβ0 hβ1 hlam0.le hlam1
  have hcpos : 0 < propFactor β lam := lt_of_lt_of_le hlam0 hl
  constructor
  · exact (le_div_iff₀ hcpos).mpr (by nlinarith [p.a_pos, hu])
  · exact div_le_div_of_nonneg_left p.a_pos.le hlam0 hl

/-- Two-point graph node cohesive forces `(p_i, p_j)` at fixed damages `(D_ii, D_jj, D_ij)`
(eq. A1-5). -/
noncomputable def twoPointForceI (p : BilinearParams) (β w_ii w_ij D_ii D_ij g_i g_j : ℝ) : ℝ :=
  w_ii * (1 - D_ii) * p.Kn * g_i +
    w_ij * (1 - D_ij) * p.Kn * ((1 + β) / 4 * g_i + (1 - β) / 4 * g_j)

noncomputable def twoPointForceJ (p : BilinearParams) (β w_jj w_ij D_jj D_ij g_i g_j : ℝ) : ℝ :=
  w_jj * (1 - D_jj) * p.Kn * g_j +
    w_ij * (1 - D_ij) * p.Kn * ((1 - β) / 4 * g_i + (1 + β) / 4 * g_j)

/-- **A1 Peak Overshoot Counterexample (T1, `λ = 0`, `β = 1/2`, eq. A1-7)**:
In the T1 two-point graph (`A_i = 1`, `w_ii = 0.5`, `w_ij = 1`, `β = 1/2`) under single-end
opening `g_i = x, g_j = 0`, at `x = a / c` (`c = √(3/8)`), the self-bond `ii` is already
softening while the cross-bond `ij` just reaches initiation `h_ij = a` (`D_ij = 0`), and
the nodal nominal traction strictly exceeds `N = 10`:
`p_i(a / c) / A_i > 10 = defaultParams.N`.
This disproves the claim that uniform-calibrated `N` bounds non-uniform nodal traction. -/
theorem A1_peak_overshoot_counterexample :
    let c := Real.sqrt (3 / 8 : ℝ)
    let x := defaultParams.a / c
    let D_ii := defaultParams.damage x
    let D_ij := defaultParams.damage (bondOpening (1 / 2) x 0)
    defaultParams.N < twoPointForceI defaultParams (1 / 2) (1 / 2) 1 D_ii D_ij x 0 := by
  intro c x D_ii D_ij
  have hc_sq : c ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_lt_one : c < 1 := by
    have : c ^ 2 < 1 ^ 2 := by rw [hc_sq]; norm_num
    nlinarith
  have hc_gt_half : (1 / 2 : ℝ) < c := by
    have : (1 / 2 : ℝ) ^ 2 < c ^ 2 := by rw [hc_sq]; norm_num
    nlinarith
  -- Show bondOpening (1/2) x 0 = a, so D_ij = 0
  have hx_pos : 0 < x := div_pos defaultParams.a_pos hc_pos
  have hhij : bondOpening (1 / 2) x 0 = defaultParams.a := by
    unfold bondOpening bondOpeningSq
    have h1 : ((x + 0) / 2) ^ 2 + (1 / 2 : ℝ) * ((0 - x) / 2) ^ 2 = (3 / 8) * x ^ 2 := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx_pos.le]
    show c * (defaultParams.a / c) = defaultParams.a
    field_simp [hc_pos.ne']
  have hDij : D_ij = 0 := by
    change defaultParams.damage (bondOpening (1 / 2) x 0) = 0
    rw [hhij]
    exact defaultParams.damage_of_le_a le_rfl
  -- Show a < x < b
  have ha_lt_x : defaultParams.a < x := by
    show defaultParams.a < defaultParams.a / c
    rw [lt_div_iff₀ hc_pos]
    nlinarith [defaultParams.a_pos, hc_lt_one]
  have hx_lt_b : x < defaultParams.b := by
    show defaultParams.a / c < defaultParams.b
    rw [div_lt_iff₀ hc_pos, defaultParams_a, defaultParams_b]
    nlinarith [hc_gt_half]
  -- Evaluate twoPointForceI at (x, 0)
  have hsec : (1 - D_ii) * defaultParams.Kn * x = defaultParams.softeningEnvelope x :=
    defaultParams.traction_eq_softeningEnvelope ha_lt_x hx_lt_b
  have hforce : twoPointForceI defaultParams (1 / 2) (1 / 2) 1 D_ii D_ij x 0 =
      (1 / 2 : ℝ) * defaultParams.softeningEnvelope x + (3 / 8 : ℝ) * defaultParams.Kn * x := by
    unfold twoPointForceI
    rw [hDij]
    have : (1 / 2 : ℝ) * (1 - D_ii) * defaultParams.Kn * x =
        (1 / 2 : ℝ) * ((1 - D_ii) * defaultParams.Kn * x) := by ring
    rw [this, hsec]
    ring
  rw [hforce]
  unfold BilinearParams.softeningEnvelope
  have hx_eq : x = (1 / 100 : ℝ) / c := by
    show defaultParams.a / c = (1 / 100 : ℝ) / c
    rw [defaultParams_a]
  rw [defaultParams_a, defaultParams_b, hx_eq]
  unfold defaultParams
  simp only []
  -- Simplify algebraically: LHS = 10, RHS = (5/9) * (10 - 1/c) + 15/(4c) = 50/9 + (115/36)/c
  -- Since c < 115 / 160 = 23 / 32 (as (23/32)^2 = 529/1024 > 384/1024 = 3/8),
  -- RHS > 50/9 + (115/36) * (32/23) = 50/9 + 40/9 = 90/9 = 10!
  have hc_lt : c < 23 / 32 := by
    have : c ^ 2 < (23 / 32 : ℝ) ^ 2 := by rw [hc_sq]; norm_num
    nlinarith
  have hstep : (1 / 2 : ℝ) * (10 * (1 / 10 - (1 / 100) / c) / (1 / 10 - 1 / 100)) +
      (3 / 8) * 1000 * ((1 / 100) / c) = 50 / 9 + (115 / 36) / c := by
    field_simp [hc_pos.ne']
    ring
  rw [hstep]
  have hinv : (115 / 36 : ℝ) / (23 / 32) < (115 / 36) / c :=
    div_lt_div_of_pos_left (by norm_num) hc_pos hc_lt
  linarith

/-- T1 secondary opening stiffness `k_j^+(X) = K_n (w_{jj} + w_{ij} c² (1 - D(c X)))`
where `c² = (1 + β) / 4` (eq. A1-8). -/
noncomputable def secondaryStiffness (p : BilinearParams) (β w_jj w_ij X : ℝ) : ℝ :=
  p.Kn * (w_jj + w_ij * ((1 + β) / 4) * (1 - p.damage (Real.sqrt ((1 + β) / 4) * X)))

/-- **Decomposition of secondary opening stiffness drop (eqs. A1-9 & A1-10)**:
Under row normalization `w_{jj} + (1/2) w_{ij} = A_j`,
`A_j K_n - k_j^+(X) = Δk_coup + Δk_hist(X)`,
where `Δk_coup = K_n w_{ij} (1 - β) / 4` depends only on intact elastic coupling
and `Δk_hist(X) = K_n w_{ij} ((1 + β) / 4) D(c X)` depends on bond history degradation. -/
theorem secondaryStiffness_decomposition (p : BilinearParams) (β A_j w_jj w_ij X : ℝ)
    (hnorm : w_jj + (1 / 2 : ℝ) * w_ij = A_j) :
    A_j * p.Kn - secondaryStiffness p β w_jj w_ij X =
      p.Kn * w_ij * ((1 - β) / 4) +
      p.Kn * w_ij * ((1 + β) / 4) * p.damage (Real.sqrt ((1 + β) / 4) * X) := by
  unfold secondaryStiffness
  rw [← hnorm]
  ring

/-- T1 exact secondary opening stiffness values: `k_j^+(0) = 875` and `k_j^+(0.17) = 500`. -/
theorem T1_secondaryStiffness_exact :
    secondaryStiffness defaultParams (1 / 2) (1 / 2) 1 0 = 875 ∧
    secondaryStiffness defaultParams (1 / 2) (1 / 2) 1 (17 / 100) = 500 := by
  constructor
  · unfold secondaryStiffness
    have hD0 : defaultParams.damage (Real.sqrt ((1 + 1 / 2 : ℝ) / 4) * 0) = 0 := by
      rw [mul_zero]
      exact defaultParams.damage_of_le_a (by rw [defaultParams_a]; norm_num)
    rw [hD0]
    unfold defaultParams
    norm_num
  · unfold secondaryStiffness
    have hge : defaultParams.b ≤ Real.sqrt ((1 + 1 / 2 : ℝ) / 4) * (17 / 100) := by
      rw [defaultParams_b]
      have hsq : (1 / 10 : ℝ) ^ 2 ≤ (Real.sqrt ((1 + 1 / 2 : ℝ) / 4) * (17 / 100)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hnn : 0 ≤ Real.sqrt ((1 + 1 / 2 : ℝ) / 4) * (17 / 100) := by positivity
      nlinarith
    rw [defaultParams.damage_of_ge_b hge]
    unfold defaultParams
    norm_num

/-! ### Task A2: Rigid-Body Motion Invariance, Cross-Point Refutation & Unilateral Contact -/

/-- Co-located opening `g(x, y) = u^+(x, y) - u^-(x, y)` vanishes identically under any
common rigid-body translation and small rotation `u^+(x, y) = u^-(x, y) = u₀ + θ_x x + θ_y y`
(eq. A2-3). -/
theorem colocated_opening_rigidBody_zero (u₀ θ_x θ_y x y : ℝ) :
    let u := fun (px py : ℝ) => u₀ + θ_x * px + θ_y * py
    u x y - u x y = 0 := by
  intro u; ring

theorem rigidBody_zero_bond_state (p : BilinearParams) (β w_ii w_ij : ℝ)
    (u₀ θ_x θ_y x_i y_i x_j y_j : ℝ) :
    let u := fun (px py : ℝ) => u₀ + θ_x * px + θ_y * py
    let g_i := u x_i y_i - u x_i y_i
    let g_j := u x_j y_j - u x_j y_j
    bondOpening β g_i g_j = 0 ∧
    twoPointForceI p β w_ii w_ij 0 0 g_i g_j = 0 ∧
    twoPointForceJ p β w_ii w_ij 0 0 g_i g_j = 0 := by
  intro u g_i g_j
  have hgi : g_i = 0 := sub_self _
  have hgj : g_j = 0 := sub_self _
  rw [hgi, hgj]
  refine ⟨?_, ?_, ?_⟩
  · unfold bondOpening bondOpeningSq; simp
  · unfold twoPointForceI; ring
  · unfold twoPointForceJ; ring

/-- **A2 Refutation of Cross-Point Displacement Difference `u^+(x_j) - u^-(x_i)` (T2)**:
Under common small rigid-body rotation `u±(x) = u₀ + 0.005 x` with `x_j - x_i = 3`,
the cross-point difference equals `0.015 > a = 0.01` and induces spurious damage
`D(0.015) = 10/27 > 0`. -/
theorem A2_crossPoint_diff_refutation (u₀ x_i : ℝ) :
    let u := fun (x : ℝ) => u₀ + (5 / 1000 : ℝ) * x
    let x_j := x_i + 3
    let h_bad := u x_j - u x_i
    h_bad = 3 / 200 ∧
    defaultParams.a < h_bad ∧
    defaultParams.damage h_bad = 10 / 27 ∧
    0 < defaultParams.damage h_bad := by
  intro u x_j h_bad
  have hval : h_bad = 3 / 200 := by
    change (u₀ + (5 / 1000 : ℝ) * (x_i + 3)) - (u₀ + (5 / 1000 : ℝ) * x_i) = 3 / 200
    ring
  have ha : defaultParams.a < h_bad := by rw [hval, defaultParams_a]; norm_num
  have hb : h_bad < defaultParams.b := by rw [hval, defaultParams_b]; norm_num
  have hD : defaultParams.damage h_bad = 10 / 27 := by
    rw [defaultParams.damage_of_mem_Ioo ha hb, hval, defaultParams_a, defaultParams_b]
    norm_num
  exact ⟨hval, ha, hD, by rw [hD]; norm_num⟩

/-- Exact unilateral contact KKT complementarity system at an isolated interface node (eq. A2-2). -/
structure ContactKKT (p_j F_j g_j P_j : ℝ) : Prop where
  equilibrium : p_j - F_j - P_j = 0
  gap_nonneg : 0 ≤ g_j
  multiplier_nonneg : 0 ≤ P_j
  complementarity : g_j * P_j = 0

/-- **T2 Closed-End Cohesive Force & Detachment Threshold (eq. A2-4)**:
At `g_i = 0.008`, intact `g_j = 0` yields `p_j = 1` N.
- For `0 ≤ F_j ≤ 1`, `(g_j = 0, P_j = 1 - F_j)` satisfies KKT.
- For `1 < F_j`, remaining closed `g_j = 0` violates `P_j ≥ 0` (forces detachment);
  the detached branch `(g_j = (F_j - 1) / 875, P_j = 0)` satisfies KKT. -/
theorem T2_closed_branch_KKT {F_j : ℝ} (hF : F_j ≤ 1) :
    let p_j := twoPointForceJ defaultParams (1 / 2) (1 / 2) 1 0 0 (8 / 1000) 0
    p_j = 1 ∧ ContactKKT p_j F_j 0 (1 - F_j) := by
  intro p_j
  have hpj : p_j = 1 := by
    unfold p_j twoPointForceJ defaultParams
    norm_num
  refine ⟨hpj, ⟨?_, le_rfl, by linarith, by ring⟩⟩
  linarith

theorem T2_detachment_forced {F_j P_j : ℝ} (hF : 1 < F_j) :
    let p_j := twoPointForceJ defaultParams (1 / 2) (1 / 2) 1 0 0 (8 / 1000) 0
    ¬ ContactKKT p_j F_j 0 P_j := by
  intro p_j hKKT
  have hpj : p_j = 1 := by unfold p_j twoPointForceJ defaultParams; norm_num
  linarith [hKKT.equilibrium, hKKT.multiplier_nonneg]

theorem T2_detached_branch_KKT {F_j : ℝ} (hF : 1 < F_j) :
    let g_j := (F_j - 1) / 875
    let p_j := twoPointForceJ defaultParams (1 / 2) (1 / 2) 1 0 0 (8 / 1000) g_j
    ContactKKT p_j F_j g_j 0 := by
  intro g_j p_j
  have hpj : p_j = 875 * g_j + 1 := by
    unfold p_j twoPointForceJ defaultParams
    ring
  refine ⟨?_, ?_, le_rfl, by ring⟩
  · rw [hpj]; unfold g_j; ring
  · unfold g_j; linarith

/-- **Non-uniqueness of `(P_j, R_sup)` under coincident fixed support `g_j = 0`**:
For `F_j ∈ [0, 1]`, infinitely many pairs `(P_j ≥ 0, R_sup)` satisfy `p_j - F_j - P_j - R_sup = 0`
(for example `(0, 1 - F_j)` and `(1 - F_j, 0)` when `F_j < 1`). -/
theorem T2_fixed_support_nonunique {F_j : ℝ} (hF : F_j < 1) :
    let p_j : ℝ := 1
    ∃ P₁ R₁ P₂ R₂ : ℝ,
      0 ≤ P₁ ∧ 0 ≤ P₂ ∧ P₁ ≠ P₂ ∧
      p_j - F_j - P₁ - R₁ = 0 ∧ p_j - F_j - P₂ - R₂ = 0 := by
  refine ⟨0, 1 - F_j, 1 - F_j, 0, le_rfl, by linarith, by linarith, by ring, by ring⟩

/-- At `F_j = 1.2 > 1` under coincident fixed support `g_j = 0`, `P_j + R_j = 1 - F_j = -0.2`
still admits infinitely many feasible decompositions with `P_j ≥ 0` (e.g. `(0, -0.2)` and
`(0.5, -0.7)`), so `F_j > 1` under a fixed support does not imply detachment. -/
theorem T2_fixed_support_F12_nonunique :
    ∃ P₁ R₁ P₂ R₂ : ℝ,
      0 ≤ P₁ ∧ 0 ≤ P₂ ∧ P₁ ≠ P₂ ∧
      (1 : ℝ) - (6 / 5 : ℝ) - P₁ - R₁ = 0 ∧
      (1 : ℝ) - (6 / 5 : ℝ) - P₂ - R₂ = 0 := by
  refine ⟨0, -1 / 5, 1 / 2, -7 / 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Positive-part projection matrix `J = diag(1_{g_k > 0})` for penalty contact (Item 01). -/
noncomputable def penaltyProjJ (g : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun k => if 0 < g k then 1 else 0

/-- **Projected Cohesive Force & Tangent under Penalty Contact (Item 01)**:
When `g_i > 0` and `g_j < 0`, `J = diag(1, 0)`, so the projected cohesive force `(Jᵀ f_+) 1 = 0`
and the projected cohesive tangent `Jᵀ K_+ J` has zero cross-coupling entries `(0, 1)`, `(1, 0)`,
and `(1, 1)` — no cohesive pull from node `i` leaks into the penetration side `g_j < 0`. -/
theorem penalty_proj_negative_decouples (g_i : ℝ) {g_j : ℝ} (hj : g_j < 0)
    (f : Fin 2 → ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    let J := penaltyProjJ ![g_i, g_j]
    (J.transpose.mulVec f) 1 = 0 ∧
    (J.transpose * K * J) 0 1 = 0 ∧
    (J.transpose * K * J) 1 0 = 0 ∧
    (J.transpose * K * J) 1 1 = 0 := by
  intro J
  have hj' : ¬ (0 : ℝ) < g_j := not_lt.mpr hj.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [J, penaltyProjJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hj']
  · simp [J, penaltyProjJ, Matrix.mul_apply, Fin.sum_univ_two, hj']
  · simp [J, penaltyProjJ, Matrix.mul_apply, Fin.sum_univ_two, hj']
  · simp [J, penaltyProjJ, Matrix.mul_apply, Fin.sum_univ_two, hj']

/-- **Exact Penalty-Contact Internal Energy Difference (Item 01)**:
For `g_i = 0.008`, `y = g_j`, `K_n = 1000`, `K_c = 2000`, `A_j = 1`, `w_ii = w_jj = 1/2`,
`w_ij = 1`, `β = 1/2`, the intact penalty-contact potential satisfies
`E_tot(y) - E_tot(0) = 1000 (y⁻)² + y⁺ + 437.5 (y⁺)²`. -/
noncomputable def T2_penaltyEnergyDiff (y : ℝ) : ℝ :=
  1000 * (min y 0) ^ 2 + max y 0 + (875 / 2 : ℝ) * (max y 0) ^ 2

theorem T2_penaltyEnergyDiff_eq_intact (y : ℝ) :
    let g_i : ℝ := 8 / 1000
    let E : ℝ → ℝ := fun z =>
      (1 / 2 : ℝ) * (1 / 2) * 1000 * g_i ^ 2 +
      (1 / 2 : ℝ) * (1 / 2) * 1000 * (max z 0) ^ 2 +
      (1 / 2 : ℝ) * 1 * 1000 * bondOpeningSq (1 / 2) g_i (max z 0) +
      (1 / 2 : ℝ) * 1 * 2000 * (min z 0) ^ 2
    E y - E 0 = T2_penaltyEnergyDiff y := by
  intro g_i E
  dsimp only [E, T2_penaltyEnergyDiff]
  unfold bondOpeningSq
  have hmax0 : max (0 : ℝ) 0 = 0 := max_self 0
  have hmin0 : min (0 : ℝ) 0 = 0 := min_self 0
  rw [hmax0, hmin0]
  ring

/-- Potential-derived penalty-contact nodal force on the open branches `y < 0` and `y > 0`
(Item 01): `2000 y` on `y < 0` (left limit `0`), `1 + 875 y` on `y > 0` (right limit `1`),
with zero-point Clarke subdifferential `[0, 1]` N. -/
noncomputable def T2_penaltyForce_neg (y : ℝ) : ℝ := 2000 * y
noncomputable def T2_penaltyForce_pos (y : ℝ) : ℝ := 1 + 875 * y

/-- **Withdrawal of Spontaneous Zero-Force Penetration & Subdifferential Equilibrium (Item 01)**:
- On `y < 0`, `p_j(y) = 2000 y < 0`, so at `y = -0.0005` the force is `-1 ≠ 0` (not in equilibrium);
- Left limit at `0⁻` is `0`, right limit at `0⁺` is `1`, so `0 ∈ [0, 1]`: `y = 0` is the unique
  zero-force equilibrium;
- Left slope is `2000` N/mm and right slope is `875` N/mm (`2000 ≠ 875`). -/
theorem T2_penalty_no_zero_force_penetration :
    T2_penaltyForce_neg (-1 / 2000) = -1 ∧
    T2_penaltyForce_neg (-1 / 2000) ≠ 0 ∧
    (∀ y < 0, T2_penaltyForce_neg y < 0) ∧
    (∀ y > 0, 1 < T2_penaltyForce_pos y) ∧
    T2_penaltyForce_neg 0 = 0 ∧
    T2_penaltyForce_pos 0 = 1 ∧
    (0 : ℝ) ∈ Set.Icc (T2_penaltyForce_neg 0) (T2_penaltyForce_pos 0) ∧
    (2000 : ℝ) ≠ 875 := by
  unfold T2_penaltyForce_neg T2_penaltyForce_pos
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, by norm_num⟩
  · intro y hy; linarith
  · intro y hy; linarith
  · constructor <;> norm_num

/-- **Closed-Loop Work Conservation vs. Buggy Negative-Side Coupling (Item 01)**:
Around the intact closed loop `(0,0) → (0.008,0) → (0.008,-0.0005) → (0,-0.0005) → (0,0)`:
- Potential-derived penalty force gives segment works `(0.028, +0.00025, -0.028, -0.00025)`
  and exact net work `0`;
- Retaining the erroneous `+125 g_i` cohesive term on `y < 0` gives segment 2 work `-0.00025`
  and non-zero net work `-0.0005` N·mm (`+0.0005` N·mm on the reversed loop), violating
  elastic work conservation. -/
theorem T2_penalty_closed_loop_work :
    let W1 : ℝ := (1 / 2 : ℝ) * 875 * (8 / 1000 : ℝ) ^ 2
    let W2_corr : ℝ := (1 / 2 : ℝ) * 2000 * (-1 / 2000 : ℝ) ^ 2
    let W3 : ℝ := -((1 / 2 : ℝ) * 875 * (8 / 1000 : ℝ) ^ 2)
    let W4 : ℝ := -((1 / 2 : ℝ) * 2000 * (-1 / 2000 : ℝ) ^ 2)
    let W2_buggy : ℝ := 125 * (8 / 1000 : ℝ) * (-1 / 2000 : ℝ) + W2_corr
    W1 = 7 / 250 ∧
    W2_corr = 1 / 4000 ∧
    W1 + W2_corr + W3 + W4 = 0 ∧
    W2_buggy = -1 / 4000 ∧
    W1 + W2_buggy + W3 + W4 = -1 / 2000 ∧
    -(W1 + W2_buggy + W3 + W4) = 1 / 2000 := by
  norm_num

end PDCZM
end PeriLean
