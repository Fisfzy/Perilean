import PeriLean.PDCZM.NonlocalBond
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace PeriLean
namespace PDCZM

/-!
# Irreversible Evolution, Path Work & Consistent Algorithmic Tangent (任务 B1 与 B2)

This module formalizes:
1. **Task B1 — Irreversible Evolution & Path Work**:
   - Quadratic expansion `h²(z₀ + α Δz) = c₂ α² + c₁ α + c₀` (`eq. B1-1`) with `c₂ ≥ 0`.
   - Convexity / endpoint maximum theorem (`eq. B1-2`): for `α ∈ [0, 1]`,
     `h(z₀ + α Δz) ≤ max (h z₀) (h (z₀ + Δz))`, so `H_new = max H_old (max h₀ h₁)`.
   - Subdivision invariance and trial-step rejection invariance.
   - Closed-form single-bond energy balance `W = ΔE + Δ𝒟` on fixed-damage subintervals (`eq. B1-5`)
     and active-softening subintervals (`eq. B1-6`), plus instantaneous power identity (`eq. B1-4`).
   - Exact T3 two-path history difference: `Q_B - Q_A = 1 / 90` (`x = 1.2 a`).
2. **Task B2 — Four-Surface Forces & Consistent Algorithmic Tangent**:
   - Mapping matrix `B_e` (`eq. B2-1`), generalized force `f_z = w (1 - D) K_n M z`,
     and four-surface force `f_{q_e} = B_eᵀ f_z` (`eq. B2-2`).
   - Exact self-equilibrium (zero net force and zero net moment), rigid-body nullspace
     (common translation and small rotation), and endpoint-swap equivariance (`i ↔ j`).
   - Secant tangent `K_{z,sec}` (`eq. B2-4`), active-softening consistent tangent
     `K_{z,tan} = w K_n [(1 - D) M - (D'(h)/h) (M z)(M z)ᵀ]` (`eq. B2-5`), and
     4×4 assembled matrix `K_{q_e} = B_eᵀ K_z B_e` (`eq. B2-6`).
   - Symmetry of `K_z` and `K_{q_e}`, radial negative softening eigenvalue direction
     `zᵀ K_{z,tan} z = -w N h² / (b - a) < 0`, and `M`-orthogonal positive stiffness direction.
   - Exact directional derivative (`HasDerivAt`) of active-softening trial force equals
     `K_{z,tan} δz`.
-/

/-! ### Task B1: Quadratic Convexity, Endpoint Maximum & Energy Balance -/

/-- Quadratic expansion of `h²(z₀ + α Δz)` along a linear segment (eq. B1-1). -/
theorem bondOpeningSq_linear_segment (β g₀ g₁ dg₀ dg₁ α : ℝ) :
    bondOpeningSq β (g₀ + α * dg₀) (g₁ + α * dg₁) =
      bondOpeningSq β dg₀ dg₁ * α ^ 2 +
      2 * ((1 + β) / 4 * (g₀ * dg₀ + g₁ * dg₁) + (1 - β) / 4 * (g₀ * dg₁ + g₁ * dg₀)) * α +
      bondOpeningSq β g₀ g₁ := by
  unfold bondOpeningSq
  ring

/-- **Convexity / Endpoint Maximum Theorem for `h²` (eq. B1-2)**:
For `0 < β` and `0 ≤ α ≤ 1`, `h²(z₀ + α Δz) ≤ max (h² z₀) (h² (z₀ + Δz))`. -/
theorem bondOpeningSq_linear_le_max_endpoints {β : ℝ} (hβ : 0 < β)
    (g₀ g₁ dg₀ dg₁ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    bondOpeningSq β (g₀ + α * dg₀) (g₁ + α * dg₁) ≤
      max (bondOpeningSq β g₀ g₁) (bondOpeningSq β (g₀ + dg₀) (g₁ + dg₁)) := by
  set h0 := bondOpeningSq β g₀ g₁
  set h1 := bondOpeningSq β (g₀ + dg₀) (g₁ + dg₁)
  set c2 := bondOpeningSq β dg₀ dg₁
  have hc2 : 0 ≤ c2 := bondOpeningSq_nonneg hβ dg₀ dg₁
  have hconvex : bondOpeningSq β (g₀ + α * dg₀) (g₁ + α * dg₁) =
      (1 - α) * h0 + α * h1 - α * (1 - α) * c2 := by
    dsimp only [h0, h1, c2]
    unfold bondOpeningSq
    ring
  rw [hconvex]
  have hsub : 0 ≤ α * (1 - α) * c2 :=
    mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) hc2
  have hlin : (1 - α) * h0 + α * h1 ≤ max h0 h1 := by
    have hm0 : h0 ≤ max h0 h1 := le_max_left _ _
    have hm1 : h1 ≤ max h0 h1 := le_max_right _ _
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    nlinarith
  linarith

/-- **Endpoint Maximum Theorem for scalar bond opening `h` (eq. B1-2)**:
For `0 < β` and `0 ≤ α ≤ 1`, `h(z₀ + α Δz) ≤ max (h z₀) (h (z₀ + Δz))`. -/
theorem bondOpening_linear_le_max_endpoints {β : ℝ} (hβ : 0 < β)
    (g₀ g₁ dg₀ dg₁ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    bondOpening β (g₀ + α * dg₀) (g₁ + α * dg₁) ≤
      max (bondOpening β g₀ g₁) (bondOpening β (g₀ + dg₀) (g₁ + dg₁)) := by
  unfold bondOpening
  have hsq := bondOpeningSq_linear_le_max_endpoints hβ g₀ g₁ dg₀ dg₁ hα0 hα1
  rcases le_total (bondOpeningSq β g₀ g₁) (bondOpeningSq β (g₀ + dg₀) (g₁ + dg₁)) with hle | hle
  · rw [max_eq_right hle] at hsq
    exact (Real.sqrt_le_sqrt hsq).trans (le_max_right _ _)
  · rw [max_eq_left hle] at hsq
    exact (Real.sqrt_le_sqrt hsq).trans (le_max_left _ _)

/-- **Subdivision Invariance of Endpoint History Update**:
Inserting an intermediate sample point `z_m = z₀ + α Δz` (`α ∈ [0, 1]`) leaves the
accepted history `H_new = max H_old (max h₀ h₁)` and cumulative dissipation unchanged. -/
theorem history_subdivision_invariant {β : ℝ} (hβ : 0 < β) (H_old g₀ g₁ dg₀ dg₁ : ℝ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let h0 := bondOpening β g₀ g₁
    let hm := bondOpening β (g₀ + α * dg₀) (g₁ + α * dg₁)
    let h1 := bondOpening β (g₀ + dg₀) (g₁ + dg₁)
    max (max H_old (max h0 hm)) h1 = max H_old (max h0 h1) := by
  intro h0 hm h1
  have hle : hm ≤ max h0 h1 := bondOpening_linear_le_max_endpoints hβ g₀ g₁ dg₀ dg₁ hα0 hα1
  have h1' : max h0 hm ≤ max h0 h1 := max_le (le_max_left _ _) hle
  apply le_antisymm
  · exact max_le (max_le (le_max_left _ _) (h1'.trans (le_max_right _ _)))
      ((le_max_right h0 h1).trans (le_max_right _ _))
  · exact max_le ((le_max_left H_old (max h0 hm)).trans (le_max_left _ _))
      (max_le (((le_max_left h0 hm).trans (le_max_right H_old _)).trans (le_max_left _ _))
        (le_max_right _ _))

/-- **Fixed-Damage Subinterval Energy Balance (eq. B1-5)**:
At constant damage `D`, `W = (1/2) w (1 - D) K_n (h₁² - h₀²) = ΔE` with `Δ𝒟 = 0`. -/
theorem fixed_damage_energy_balance (p : BilinearParams) (w D h₀ h₁ : ℝ) :
    (1 / 2 : ℝ) * w * (1 - D) * p.Kn * (h₁ ^ 2 - h₀ ^ 2) =
      (w * p.freeEnergy h₁ D - w * p.freeEnergy h₀ D) + 0 := by
  unfold BilinearParams.freeEnergy
  ring

/-- **Active-Softening Subinterval Closed-Form Work & Energy Balance (eq. B1-6)**:
For `a < h₀ ≤ h₁ < b`, integrating the softening envelope traction `N (b - h) / (b - a)`
from `h₀` to `h₁` yields
`W = w * (N / (b - a)) * (b (h₁ - h₀) - (h₁² - h₀²) / 2) = ΔE + w * (Q(h₁) - Q(h₀))`. -/
theorem active_softening_energy_balance (p : BilinearParams) (w : ℝ) {h₀ h₁ : ℝ}
    (ha₀ : p.a < h₀) (hb₀ : h₀ < p.b) (ha₁ : p.a < h₁) (hb₁ : h₁ < p.b) :
    w * (p.N / (p.b - p.a)) * (p.b * (h₁ - h₀) - (h₁ ^ 2 - h₀ ^ 2) / 2) =
      (w * p.freeEnergy h₁ (p.damage h₁) - w * p.freeEnergy h₀ (p.damage h₀)) +
      w * (p.dissipation h₁ - p.dissipation h₀) := by
  unfold BilinearParams.freeEnergy
  rw [p.one_sub_damage_of_mem_Ioo ha₀ hb₀, p.one_sub_damage_of_mem_Ioo ha₁ hb₁,
      p.dissipation_of_mem_Icc ha₀.le hb₀.le, p.dissipation_of_mem_Icc ha₁.le hb₁.le]
  have hh0 : h₀ ≠ 0 := (lt_trans p.a_pos ha₀).ne'
  have hh1 : h₁ ≠ 0 := (lt_trans p.a_pos ha₁).ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  have hKna : p.Kn * p.a = p.N := p.Kn_mul_a
  have hNb : p.N * p.b = 2 * p.GIc := p.N_mul_b
  have hGIc : p.GIc = p.N * p.b / 2 := by linarith
  rw [hGIc, ← hKna]
  field_simp [hh0, hh1, hba]
  ring

/-- **Instantaneous Power Balance along Active Softening (eq. B1-4)**:
For `a < h < b`, the derivative of `w (ψ(h, D(h)) + Q(h))` with respect to `h`
equals `w * t(h, D(h)) = w * N (b - h) / (b - a)`. -/
theorem hasDerivAt_softening_total_work (p : BilinearParams) (w : ℝ) {h : ℝ}
    (ha : p.a < h) (hb : h < p.b) :
    HasDerivAt (fun x => w * (p.freeEnergy x (p.damage x) + p.dissipation x))
      (w * p.traction h (p.damage h)) h := by
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  have hKna : p.Kn * p.a = p.N := p.Kn_mul_a
  have hNb : p.N * p.b = 2 * p.GIc := p.N_mul_b
  have hEq : (fun x => w * (p.freeEnergy x (p.damage x) + p.dissipation x)) =ᶠ[nhds h]
      fun x => w * ((1 / 2 : ℝ) * p.N * (p.b - x) * x / (p.b - p.a) +
        p.GIc * (x - p.a) / (p.b - p.a)) := by
    filter_upwards [Ioo_mem_nhds ha hb] with x hx
    unfold BilinearParams.freeEnergy
    rw [p.one_sub_damage_of_mem_Ioo hx.1 hx.2, p.dissipation_of_mem_Icc hx.1.le hx.2.le]
    have hx0 : x ≠ 0 := (lt_trans p.a_pos hx.1).ne'
    congr 1
    rw [← hKna]
    field_simp [hx0, hba]
  have hd1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * p.N * (p.b - x) * x / (p.b - p.a))
      ((1 / 2 : ℝ) * p.N * (p.b - 2 * h) / (p.b - p.a)) h := by
    have hpoly : (fun x : ℝ => (1 / 2 : ℝ) * p.N * (p.b - x) * x / (p.b - p.a)) =
        fun x => ((1 / 2 : ℝ) * p.N / (p.b - p.a)) * (p.b * x - x ^ 2) := by
      ext x; ring
    rw [hpoly]
    have hbx : HasDerivAt (fun x : ℝ => p.b * x) (p.b * 1) h :=
      (hasDerivAt_id h).const_mul p.b
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    have hsub := (hbx.sub hx2).const_mul ((1 / 2 : ℝ) * p.N / (p.b - p.a))
    convert hsub using 1
    ring
  have hd2 : HasDerivAt (fun x : ℝ => p.GIc * (x - p.a) / (p.b - p.a))
      (p.GIc / (p.b - p.a)) h := by
    have h1 : HasDerivAt (fun x : ℝ => x - p.a) (1 - 0) h :=
      (hasDerivAt_id h).sub (hasDerivAt_const h p.a)
    have h2 := (h1.const_mul p.GIc).div_const (p.b - p.a)
    convert h2 using 1
    ring
  have hsum := (hd1.add hd2).const_mul w
  have hval : w * ((1 / 2 : ℝ) * p.N * (p.b - 2 * h) / (p.b - p.a) + p.GIc / (p.b - p.a)) =
      w * p.traction h (p.damage h) := by
    rw [p.traction_eq_softeningEnvelope ha hb]
    unfold BilinearParams.softeningEnvelope
    have hGIc : p.GIc = p.N * p.b / 2 := by linarith
    rw [hGIc]
    field_simp [hba]
    ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq hEq

/-- **T3 Two-Path History Difference**:
At `x = 1.2 a = 3/250`, Path A reaches cross-bond peak `c x < a` (zero cross-bond dissipation),
while Path B passes through `(x, x)` reaching `x > a`, yielding exact dissipation excess
`Q_B - Q_A = 1 / 90` N·mm. -/
theorem T3_path_dissipation_difference :
    let x : ℝ := (6 / 5 : ℝ) * defaultParams.a
    let h_A := bondOpening (1 / 2) x 0
    let h_B := bondOpening (1 / 2) x x
    h_A < defaultParams.a ∧
    defaultParams.a < h_B ∧
    defaultParams.dissipation h_A = 0 ∧
    defaultParams.dissipation h_B - defaultParams.dissipation h_A = 1 / 90 := by
  intro x h_A h_B
  have hx : x = 3 / 250 := by
    show (6 / 5 : ℝ) * defaultParams.a = 3 / 250
    rw [defaultParams_a]; norm_num
  have hA_lt : h_A < defaultParams.a := by
    show Real.sqrt (bondOpeningSq (1 / 2) x 0) < defaultParams.a
    have hsq : bondOpeningSq (1 / 2) x 0 < defaultParams.a ^ 2 := by
      unfold bondOpeningSq
      rw [hx, defaultParams_a]
      norm_num
    calc Real.sqrt (bondOpeningSq (1 / 2) x 0)
        < Real.sqrt (defaultParams.a ^ 2) :=
          Real.sqrt_lt_sqrt (bondOpeningSq_nonneg (by norm_num) x 0) hsq
      _ = defaultParams.a := Real.sqrt_sq defaultParams.a_pos.le
  have hB_eq : h_B = x := bondOpening_uniform x (by rw [hx]; norm_num)
  have hB_gt : defaultParams.a < h_B := by rw [hB_eq, hx, defaultParams_a]; norm_num
  have hB_lt : h_B < defaultParams.b := by rw [hB_eq, hx, defaultParams_b]; norm_num
  have hQA : defaultParams.dissipation h_A = 0 := defaultParams.dissipation_of_le_a hA_lt.le
  have hQB : defaultParams.dissipation h_B = 1 / 90 := by
    rw [defaultParams.dissipation_of_mem_Icc hB_gt.le hB_lt.le, hB_eq, hx,
        defaultParams_a, defaultParams_b]
    unfold defaultParams; norm_num
  exact ⟨hA_lt, hB_gt, hQA, by rw [hQA, hQB]; ring⟩

/-! ### Task B2: Four-Surface Forces & Consistent Algorithmic Tangent -/

/-- Kinematic mapping matrix `B_e : ℝ⁴ → ℝ²` from four surface DOFs
`q_e = (u⁻_i, u⁺_i, u⁻_j, u⁺_j)ᵀ` to gap vector `z = (g_i, g_j)ᵀ` (eq. B2-1). -/
def mappingBe : Matrix (Fin 2) (Fin 4) ℝ :=
  !![-1, 1, 0, 0;
      0, 0, -1, 1]

/-- Generalized bond force `f_z = w (1 - D) K_n M z` (eq. B2-2). -/
noncomputable def bondForceZ (p : BilinearParams) (β w D : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (w * (1 - D) * p.Kn) • (metricMatrix β).mulVec z

/-- Four-surface element force `f_{q_e} = B_eᵀ f_z` (eq. B2-2). -/
noncomputable def surfaceForce (p : BilinearParams) (β w D : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (Matrix.transpose mappingBe).mulVec (bondForceZ p β w D (mappingBe.mulVec q))

/-- **Self-Equilibrium (Zero Net Vertical Force)**:
`∑ k : Fin 4, f_{q_e}(k) = 0` for any `q_e`. -/
theorem surfaceForce_net_force_zero (p : BilinearParams) (β w D : ℝ) (q : Fin 4 → ℝ) :
    ∑ k : Fin 4, surfaceForce p β w D q k = 0 := by
  unfold surfaceForce
  simp only [Fin.sum_univ_four, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mappingBe,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  norm_num

/-- **Self-Equilibrium (Zero Net Moment about any axis)**:
`(f₀ + f₁) x_i + (f₂ + f₃) x_j = 0` for any coordinates `x_i, x_j`. -/
theorem surfaceForce_net_moment_zero (p : BilinearParams) (β w D x_i x_j : ℝ) (q : Fin 4 → ℝ) :
    let f := surfaceForce p β w D q
    (f 0 + f 1) * x_i + (f 2 + f 3) * x_j = 0 := by
  intro f
  have hf : f = surfaceForce p β w D q := rfl
  rw [hf]
  unfold surfaceForce
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mappingBe,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  norm_num

/-- **Rigid-Body Nullspace of `B_e`**:
Any common surface motion `q_rb = (v_i, v_i, v_j, v_j)` (covering both common translation
`v_i = v_j = u₀` and common small rotation `v_i = u₀ + θ x_i, v_j = u₀ + θ x_j`) lies in
`ker(B_e)` and produces zero surface force. -/
theorem mappingBe_rigidBody_zero (v_i v_j : ℝ) :
    mappingBe.mulVec ![v_i, v_i, v_j, v_j] = 0 := by
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, mappingBe, Fin.sum_univ_four]

theorem surfaceForce_rigidBody_zero (p : BilinearParams) (β w D v_i v_j : ℝ) :
    surfaceForce p β w D ![v_i, v_i, v_j, v_j] = 0 := by
  unfold surfaceForce bondForceZ
  rw [mappingBe_rigidBody_zero]
  simp

/-- **Endpoint-Swap Equivariance (`i ↔ j`)** of `bondForceZ`. -/
theorem bondForceZ_swap (p : BilinearParams) (β w D g_i g_j : ℝ) :
    bondForceZ p β w D ![g_j, g_i] 0 = bondForceZ p β w D ![g_i, g_j] 1 ∧
    bondForceZ p β w D ![g_j, g_i] 1 = bondForceZ p β w D ![g_i, g_j] 0 := by
  unfold bondForceZ
  constructor <;>
    (simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, metricMatrix,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, ite_false, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
     ring)

/-- Outer product `u vᵀ` in `ℝ²`. -/
def outer2 (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => u r * v c

/-- Fixed-damage secant tangent `K_{z,sec} = w (1 - D) K_n M` (eq. B2-4). -/
noncomputable def tangentZSecant (p : BilinearParams) (β w D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (w * (1 - D) * p.Kn) • metricMatrix β

/-- Active-softening consistent algorithmic tangent (eq. B2-5):
`K_{z,tan} = w K_n [(1 - D(h)) M - (D'(h) / h) (M z)(M z)ᵀ]`
with `D'(h) = a b / ((b - a) h²)`. -/
noncomputable def tangentZActive (p : BilinearParams) (β w : ℝ) (z : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let h := bondOpening β (z 0) (z 1)
  let Mz := (metricMatrix β).mulVec z
  let dD := p.a * p.b / ((p.b - p.a) * h ^ 2)
  (w * p.Kn) • ((1 - p.damage h) • metricMatrix β - (dD / h) • outer2 Mz Mz)

/-- 4×4 assembled surface tangent `K_{q_e} = B_eᵀ K_z B_e` (eq. B2-6). -/
noncomputable def surfaceTangent (Kz : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.transpose mappingBe) * Kz * mappingBe

theorem tangentZSecant_symm (p : BilinearParams) (β w D : ℝ) :
    Matrix.transpose (tangentZSecant p β w D) = tangentZSecant p β w D := by
  unfold tangentZSecant
  rw [Matrix.transpose_smul, metricMatrix_transpose]

theorem outer2_transpose (u : Fin 2 → ℝ) :
    Matrix.transpose (outer2 u u) = outer2 u u := by
  ext r c
  simp only [Matrix.transpose_apply, outer2, Matrix.of_apply]
  ring

theorem tangentZActive_symm (p : BilinearParams) (β w : ℝ) (z : Fin 2 → ℝ) :
    Matrix.transpose (tangentZActive p β w z) = tangentZActive p β w z := by
  unfold tangentZActive
  dsimp only []
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    metricMatrix_transpose, outer2_transpose]

theorem surfaceTangent_symm {Kz : Matrix (Fin 2) (Fin 2) ℝ}
    (hKz : Matrix.transpose Kz = Kz) :
    Matrix.transpose (surfaceTangent Kz) = surfaceTangent Kz := by
  unfold surfaceTangent
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hKz, Matrix.mul_assoc]

theorem surfaceTangent_rigidBody_zero (Kz : Matrix (Fin 2) (Fin 2) ℝ) (v_i v_j : ℝ) :
    (surfaceTangent Kz).mulVec ![v_i, v_i, v_j, v_j] = 0 := by
  unfold surfaceTangent
  rw [← Matrix.mulVec_mulVec, mappingBe_rigidBody_zero]
  simp

/-- Helper: `(outer2 u u) *ᵥ v = (u ⬝ᵥ v) • u`. -/
theorem outer2_mulVec (u v : Fin 2 → ℝ) :
    (outer2 u u).mulVec v = (dotProduct u v) • u := by
  ext r
  simp only [Matrix.mulVec, dotProduct, outer2, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

/-- **Active-Softening Radial Softening Eigen-Direction (eq. B2-5)**:
For `a < h < b`, `K_{z,tan} z = -(w N / (b - a)) (M z)` and
`zᵀ K_{z,tan} z = -(w N / (b - a)) h² < 0` (physical softening negative tangent). -/
theorem tangentZActive_radial (p : BilinearParams) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    (z : Fin 2 → ℝ) (ha : p.a < bondOpening β (z 0) (z 1))
    (hb : bondOpening β (z 0) (z 1) < p.b) :
    let h := bondOpening β (z 0) (z 1)
    (tangentZActive p β w z).mulVec z = (-(w * p.N / (p.b - p.a))) • (metricMatrix β).mulVec z ∧
    dotProduct z ((tangentZActive p β w z).mulVec z) = -(w * p.N / (p.b - p.a)) * h ^ 2 ∧
    dotProduct z ((tangentZActive p β w z).mulVec z) < 0 := by
  intro h
  have hhpos : 0 < h := lt_trans p.a_pos ha
  have hh : h ≠ 0 := hhpos.ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  have hKna : p.Kn * p.a = p.N := p.Kn_mul_a
  have hMz_z : dotProduct ((metricMatrix β).mulVec z) z = h ^ 2 := by
    have hq := bondOpeningSq_eq_quadForm β (z 0) (z 1)
    have hsq : h ^ 2 = bondOpeningSq β (z 0) (z 1) := bondOpening_sq hβ (z 0) (z 1)
    have hz : ![z 0, z 1] = z := by ext k; fin_cases k <;> rfl
    rw [hz] at hq
    rw [dotProduct_comm, hq, hsq]
  have hmul : (tangentZActive p β w z).mulVec z =
      (-(w * p.N / (p.b - p.a))) • (metricMatrix β).mulVec z := by
    unfold tangentZActive
    dsimp only []
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        outer2_mulVec]
    change (w * p.Kn) • ((1 - p.damage h) • (metricMatrix β).mulVec z -
      (p.a * p.b / ((p.b - p.a) * h ^ 2) / h) •
        (dotProduct ((metricMatrix β).mulVec z) z • (metricMatrix β).mulVec z)) = _
    rw [hMz_z, p.one_sub_damage_of_mem_Ioo ha hb]
    ext k
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← hKna]
    change w * p.Kn * (p.a * (p.b - h) / (h * (p.b - p.a)) * (metricMatrix β).mulVec z k -
      p.a * p.b / ((p.b - p.a) * h ^ 2) / h * (h ^ 2 * (metricMatrix β).mulVec z k)) =
      -(w * (p.Kn * p.a) / (p.b - p.a)) * (metricMatrix β).mulVec z k
    field_simp [hh, hba]
    ring
  have hquad : dotProduct z ((tangentZActive p β w z).mulVec z) =
      -(w * p.N / (p.b - p.a)) * h ^ 2 := by
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm, hMz_z]
  have hneg : dotProduct z ((tangentZActive p β w z).mulVec z) < 0 := by
    rw [hquad]
    have hpos : 0 < (w * p.N / (p.b - p.a)) * h ^ 2 :=
      mul_pos (div_pos (mul_pos hw p.N_pos) p.b_sub_a_pos) (sq_pos_of_pos hhpos)
    linarith
  exact ⟨hmul, hquad, hneg⟩

/-- **Active-Softening `M`-Orthogonal Positive Stiffness Direction**:
For `v` satisfying `vᵀ M z = 0` and `v ≠ 0`, `K_{z,tan} v = w (1 - D(h)) K_n (M v)` and
`vᵀ K_{z,tan} v > 0` (the direction-change term remains strictly positive definite). -/
theorem tangentZActive_orthogonal (p : BilinearParams) {β w : ℝ} (hβ : 0 < β) (hw : 0 < w)
    (z v : Fin 2 → ℝ) (ha : p.a < bondOpening β (z 0) (z 1))
    (hb : bondOpening β (z 0) (z 1) < p.b)
    (horth : dotProduct ((metricMatrix β).mulVec z) v = 0)
    (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    let h := bondOpening β (z 0) (z 1)
    (tangentZActive p β w z).mulVec v = (w * (1 - p.damage h) * p.Kn) • (metricMatrix β).mulVec v ∧
    0 < dotProduct v ((tangentZActive p β w z).mulVec v) := by
  intro h
  have hmul : (tangentZActive p β w z).mulVec v =
      (w * (1 - p.damage h) * p.Kn) • (metricMatrix β).mulVec v := by
    unfold tangentZActive
    dsimp only []
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        outer2_mulVec, horth, zero_smul, smul_zero, sub_zero]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hpos : 0 < dotProduct v ((tangentZActive p β w z).mulVec v) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have h1mD : 0 < 1 - p.damage h := by
      rw [p.one_sub_damage_of_mem_Ioo ha hb]
      exact div_pos (mul_pos p.a_pos (sub_pos.mpr hb))
        (mul_pos (lt_trans p.a_pos ha) p.b_sub_a_pos)
    have hq : 0 < dotProduct v ((metricMatrix β).mulVec v) := by
      have hqv := bondOpeningSq_eq_quadForm β (v 0) (v 1)
      have hv' : ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
      rw [hv'] at hqv
      rw [hqv]
      exact bondOpeningSq_pos_of_ne_zero hβ hv
    exact mul_pos (mul_pos (mul_pos hw h1mD) p.Kn_pos) hq
  exact ⟨hmul, hpos⟩

/-- **Exact Directional Derivative Verification of `K_{z,tan}`**:
For any state `z` in active softening (`a < h(z) < b`) and any perturbation direction `δz`,
the directional derivative of the active-softening force `ε ↦ bondForceZ p β w (D(h(z + ε δz))) (z + ε δz)`
at `ε = 0` equals `(tangentZActive p β w z) *ᵥ δz` componentwise! -/
theorem hasDerivAt_bondForceZ_active (p : BilinearParams) {β : ℝ} (hβ : 0 < β) (w : ℝ)
    (z δz : Fin 2 → ℝ) (ha : p.a < bondOpening β (z 0) (z 1))
    (hb : bondOpening β (z 0) (z 1) < p.b) (k : Fin 2) :
    HasDerivAt
      (fun ε : ℝ =>
        bondForceZ p β w
          (p.damage (bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1)))
          ![z 0 + ε * δz 0, z 1 + ε * δz 1] k)
      ((tangentZActive p β w z).mulVec δz k) 0 := by
  set h := bondOpening β (z 0) (z 1)
  have hhpos : 0 < h := lt_trans p.a_pos ha
  have hh : h ≠ 0 := hhpos.ne'
  have hhsq_pos : 0 < bondOpeningSq β (z 0) (z 1) := by
    rw [← bondOpening_sq hβ]; exact sq_pos_of_pos hhpos
  -- Derivative of h²(z + ε δz) at ε = 0 is 2 * (Mz ⬝ᵥ δz)
  set Mz := (metricMatrix β).mulVec z
  set Mδ := (metricMatrix β).mulVec δz
  have hMzδ : 2 * ((1 + β) / 4 * (z 0 * δz 0 + z 1 * δz 1) +
      (1 - β) / 4 * (z 0 * δz 1 + z 1 * δz 0)) = 2 * dotProduct Mz δz := by
    simp only [Mz, dotProduct, Matrix.mulVec, metricMatrix, Matrix.of_apply, Fin.sum_univ_two]
    norm_num; ring
  have hd_hsq : HasDerivAt (fun ε : ℝ => bondOpeningSq β (z 0 + ε * δz 0) (z 1 + ε * δz 1))
      (2 * dotProduct Mz δz) 0 := by
    have hfun : (fun ε : ℝ => bondOpeningSq β (z 0 + ε * δz 0) (z 1 + ε * δz 1)) =
        fun ε => bondOpeningSq β (δz 0) (δz 1) * ε ^ 2 +
          (2 * dotProduct Mz δz) * ε + bondOpeningSq β (z 0) (z 1) := by
      ext ε
      rw [bondOpeningSq_linear_segment, hMzδ]
    rw [hfun]
    have h1 : HasDerivAt (fun ε : ℝ => bondOpeningSq β (δz 0) (δz 1) * ε ^ 2)
        (bondOpeningSq β (δz 0) (δz 1) * (2 * 0)) 0 := by
      have hp : HasDerivAt (fun ε : ℝ => ε ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      exact hp.const_mul _
    have h2 : HasDerivAt (fun ε : ℝ => (2 * dotProduct Mz δz) * ε)
        ((2 * dotProduct Mz δz) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have h3 : HasDerivAt (fun _ : ℝ => bondOpeningSq β (z 0) (z 1)) 0 0 :=
      hasDerivAt_const 0 _
    convert (h1.add h2).add h3 using 1
    ring
  -- Derivative of h(z + ε δz) = √(h²(z + ε δz)) at ε = 0 is (Mz ⬝ᵥ δz) / h
  have hd_h : HasDerivAt (fun ε : ℝ => bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1))
      (dotProduct Mz δz / h) 0 := by
    have h0sq : bondOpeningSq β (z 0 + 0 * δz 0) (z 1 + 0 * δz 1) =
        bondOpeningSq β (z 0) (z 1) := by simp
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (bondOpeningSq β (z 0) (z 1))))
        (bondOpeningSq β (z 0 + 0 * δz 0) (z 1 + 0 * δz 1)) := by
      rw [h0sq]; exact Real.hasDerivAt_sqrt hhsq_pos.ne'
    have hcomp := hsqrt.comp (0 : ℝ) hd_hsq
    have hfn : (Real.sqrt ∘ fun ε => bondOpeningSq β (z 0 + ε * δz 0) (z 1 + ε * δz 1)) =
        fun ε => bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1) := rfl
    rw [hfn] at hcomp
    convert hcomp using 1
    change dotProduct Mz δz / h = 1 / (2 * h) * (2 * dotProduct Mz δz)
    field_simp [hh]
  -- Derivative of 1 - D(h(z + ε δz)) at ε = 0 is -(D'(h) / h) * (Mz ⬝ᵥ δz)
  have hd_D : HasDerivAt
      (fun ε : ℝ => p.damage (bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1)))
      ((p.a * p.b / ((p.b - p.a) * h ^ 2)) * (dotProduct Mz δz / h)) 0 := by
    have h0 : bondOpening β (z 0 + 0 * δz 0) (z 1 + 0 * δz 1) = h := by simp [h]
    have hD : HasDerivAt p.damage (p.a * p.b / ((p.b - p.a) * h ^ 2))
        (bondOpening β (z 0 + 0 * δz 0) (z 1 + 0 * δz 1)) := by
      rw [h0]; exact p.hasDerivAt_damage ha hb
    exact hD.comp (0 : ℝ) hd_h
  have hd_1mD : HasDerivAt
      (fun ε : ℝ => 1 - p.damage (bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1)))
      (-((p.a * p.b / ((p.b - p.a) * h ^ 2)) * (dotProduct Mz δz / h))) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hd_D using 1
    ring
  -- Derivative of (M *ᵥ (z + ε δz)) k at ε = 0 is Mδ k
  have hlin_M : (fun ε : ℝ => (metricMatrix β).mulVec ![z 0 + ε * δz 0, z 1 + ε * δz 1] k) =
      fun ε => Mz k + Mδ k * ε := by
    ext ε
    fin_cases k <;>
      (simp only [Mz, Mδ, Matrix.mulVec, dotProduct, metricMatrix, Matrix.of_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring)
  have hd_M : HasDerivAt
      (fun ε : ℝ => (metricMatrix β).mulVec ![z 0 + ε * δz 0, z 1 + ε * δz 1] k)
      (Mδ k) 0 := by
    rw [hlin_M]
    have h1 : HasDerivAt (fun ε : ℝ => Mδ k * ε) (Mδ k * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (Mδ k)
    have h2 : HasDerivAt (fun ε : ℝ => Mz k + Mδ k * ε) (0 + Mδ k * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (Mz k)).add h1
    convert h2 using 1
    ring
  -- Product rule for w * Kn * (1 - D) * (M (z + ε δz))_k
  have hprod : HasDerivAt
      (fun ε : ℝ =>
        w * p.Kn * ((1 - p.damage (bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1))) *
          (metricMatrix β).mulVec ![z 0 + ε * δz 0, z 1 + ε * δz 1] k))
      (w * p.Kn *
        (-((p.a * p.b / ((p.b - p.a) * h ^ 2)) * (dotProduct Mz δz / h)) *
          (metricMatrix β).mulVec ![z 0 + 0 * δz 0, z 1 + 0 * δz 1] k +
        (1 - p.damage (bondOpening β (z 0 + 0 * δz 0) (z 1 + 0 * δz 1))) * Mδ k)) 0 :=
    (hd_1mD.mul hd_M).const_mul (w * p.Kn)
  have hfn_eq : (fun ε : ℝ =>
      w * p.Kn * ((1 - p.damage (bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1))) *
        (metricMatrix β).mulVec ![z 0 + ε * δz 0, z 1 + ε * δz 1] k)) =
      fun ε => bondForceZ p β w
        (p.damage (bondOpening β (z 0 + ε * δz 0) (z 1 + ε * δz 1)))
        ![z 0 + ε * δz 0, z 1 + ε * δz 1] k := by
    ext ε
    unfold bondForceZ
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfn_eq] at hprod
  convert hprod using 1
  -- Simplify RHS to match (tangentZActive p β w z).mulVec δz k
  have hM0 : (metricMatrix β).mulVec ![z 0 + 0 * δz 0, z 1 + 0 * δz 1] k = Mz k := by
    have h0 := congrFun hlin_M 0
    linarith
  have hD0 : bondOpening β (z 0 + 0 * δz 0) (z 1 + 0 * δz 1) = h := by simp [h]
  rw [hM0, hD0]
  unfold tangentZActive
  dsimp only []
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, outer2_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change w * p.Kn * ((1 - p.damage h) * Mδ k -
      p.a * p.b / ((p.b - p.a) * h ^ 2) / h * (dotProduct Mz δz * Mz k)) = _
  ring

end PDCZM
end PeriLean
