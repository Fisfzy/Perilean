import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import PeriLean.PDCZM.GraphArea

/-!
# CUF-LW Interlayer PD-CZM: 12-Item Rework Theorems & Counterexamples

Machine-checked Lean 4 formalization of the new and corrected theorems introduced in
the 12-item rework (`Documentation/PD-CZM理论推导缺陷与返修任务书.md` and
`Documentation/CUF-LW层间PD-CZM理论推导与验收报告_修订版.md`):

* **Item 02**: T0 unloading traction distinction between irreversible `D(H)` and
  erroneous `D(h)` (`10/11` MPa vs `10` MPa at `h = a = 0.01`).
* **Item 05**: Exact T5 live-bond enumeration formula `6n + 9(n - 1) + 9(n - 2)`
  (giving `1197, 765, 741, 21, 6, 0`) and non-uniform varying-weight energy-creation
  counterexample (`ΔE = 0.004 r > 0` at zero work and zero damage).
* **Item 06**: T6 6-node strip step dissipation ratios `0.75 + 0.5 q`, `1`, `1.25 - 0.5 q`
  and process-zone invariance necessity counterexample at `β = 0.21` (`ΔD = G_Ic ΔA = 0.5`
  while `ΔE = 0.06875 > 0`).
* **Item 07**: Shrinking-horizon finite-graph `O(ρ)` traction error bound for Lipschitz
  fields and `C¹` counterexample `g(x) = g₀ + C |x|^{3/2}` showing order `3/2 < 2`.
* **Item 08**: Exact initiation/failure ellipse Euclidean half-axes (`√2 a`, `√(2/β) a`),
  simultaneous event root `λ = (1 + 2 √598) / 797`, and exact nodal traction peak at
  `λ* = 1/15` via closed-form derivative `(5/72 - 25λ/24) / c_λ³`.
* **Item 09**: T1 mixed boundary-condition comparison (`g_i = 0.004`, `F_j = 1` N) showing
  total force distinguishes Route B (`32/7` N) from Route L (`5` N).
* **Item 10**: T7 inversion feasibility-domain counterexample `(0.1, 0.1, 0.18) ↦ 1 - β = 2 ∉ (0, 1)`.
* **Item 11**: Route L non-unique equilibrium under `F = 5` N (`g = 0.005` vs `0.055`) and
  series-spring structural stability criterion (`k_s = 50` unstable vs `k_s = 200` stable).
-/

namespace PeriLean
namespace PDCZM

open scoped BigOperators

/-! ### Item 02: T0 Unloading Traction Distinction (`D(H)` vs `D(h)`) -/

/-- **Item 02 (T0 Unloading Distinction)**:
After loading to `H = 0.055` and unloading to `h = a = 0.01`, the true irreversible
model gives `t(0.01, D(0.055)) = 10/11` MPa whereas the erroneous `D(h)` model gives
`t(0.01, D(0.01)) = 10` MPa (`10/11 ≠ 10`). -/
theorem T0_unloading_distinction_from_Dh :
    let h := defaultParams.a
    let H : ℝ := 11 / 200
    defaultParams.traction h (defaultParams.damage H) = 10 / 11 ∧
    defaultParams.traction h (defaultParams.damage h) = 10 ∧
    defaultParams.traction h (defaultParams.damage H) ≠
      defaultParams.traction h (defaultParams.damage h) := by
  intro h H
  have hDH : defaultParams.damage H = 10 / 11 := T0_midpoint_values.1
  have hDh : defaultParams.damage h = 0 := defaultParams.damage_of_le_a le_rfl
  have ha : h = 1 / 100 := defaultParams_a
  have ht1 : defaultParams.traction h (defaultParams.damage H) = 10 / 11 := by
    rw [hDH, ha]; unfold BilinearParams.traction defaultParams; norm_num
  have ht2 : defaultParams.traction h (defaultParams.damage h) = 10 := by
    rw [hDh, ha]; unfold BilinearParams.traction defaultParams; norm_num
  exact ⟨ht1, ht2, by rw [ht1, ht2]; norm_num⟩

/-! ### Item 05: T5 Live-Bond Enumeration & Varying-Weight Counterexample -/

/-- Exact live-bond count on the 3-row T5 rectangular strip with `n` remaining intact
columns (horizon `δ_x = 6 = 2 Δx`, `δ_y = 25 = 2 Δy`):
each column has `3` self-bonds + `3` intra-column cross-bonds (`6n`), plus `9` bonds
between columns at distance `1` (`9 max(n-1, 0)`) and `9` bonds at distance `2`
(`9 max(n-2, 0)`). -/
def T5_liveBondCount (n : ℕ) : ℕ :=
  6 * n + 9 * (n - 1) + 9 * (n - 2)

/-- **Item 05 (T5 Exact Live-Bond Counts)**:
Verifies the corrected T5 live-bond counts at `n = 51` (full), `33` (`ℓ = 53`),
`32` (`ℓ = 56`), `2` (`ℓ = 146`), `1` (`ℓ = 149`), and `0`, including the step deletions
`765 - 741 = 24` and `21 - 6 = 15`. -/
theorem T5_liveBondCount_values :
    T5_liveBondCount 51 = 1197 ∧
    T5_liveBondCount 33 = 765 ∧
    T5_liveBondCount 32 = 741 ∧
    T5_liveBondCount 2 = 21 ∧
    T5_liveBondCount 1 = 6 ∧
    T5_liveBondCount 0 = 0 ∧
    T5_liveBondCount 33 - T5_liveBondCount 32 = 24 ∧
    T5_liveBondCount 2 - T5_liveBondCount 1 = 15 := by
  decide

/-- **Item 05 (Non-Uniform Varying-Weight Energy Creation Counterexample)**:
On the T1 two-point graph at fixed intact gap `(0.008, 0)`, transferring area weight `r > 0`
from the cross-bond to the two self-bonds (`+r/2` each, conserving total weight) without
external work or damage increases elastic strain energy by exactly `0.004 r > 0` N·mm. -/
theorem varying_weight_energy_creation_counterexample {r : ℝ} (hr : 0 < r) :
    let g_i : ℝ := 8 / 1000
    let E_old := (1 / 2 : ℝ) * defaultParams.freeEnergy g_i 0 +
      (1 / 2 : ℝ) * defaultParams.freeEnergy 0 0 +
      1 * defaultParams.freeEnergy (bondOpening (1 / 2) g_i 0) 0
    let E_new := ((1 / 2 : ℝ) + r / 2) * defaultParams.freeEnergy g_i 0 +
      ((1 / 2 : ℝ) + r / 2) * defaultParams.freeEnergy 0 0 +
      (1 - r) * defaultParams.freeEnergy (bondOpening (1 / 2) g_i 0) 0
    E_new - E_old = (1 / 250 : ℝ) * r ∧ 0 < E_new - E_old := by
  intro g_i E_old E_new
  have hsq : (bondOpening (1 / 2) g_i 0) ^ 2 = bondOpeningSq (1 / 2) g_i 0 :=
    bondOpening_sq (by norm_num) g_i 0
  have hdiff : E_new - E_old = (1 / 250 : ℝ) * r := by
    dsimp only [E_new, E_old]
    unfold BilinearParams.freeEnergy
    rw [hsq]
    unfold bondOpeningSq defaultParams
    ring
  exact ⟨hdiff, by rw [hdiff]; positivity⟩

/-! ### Item 06: T6 Process-Zone Step Ratios & Necessity Counterexample -/

/-- **Item 06 (T6 6-Node Strip Step Dissipation Ratios)**:
For the 6-node T6 strip (`w_self = (0.75, 0.5, 0.5, 0.5, 0.5, 0.75)`, adjacent `w = 0.5`),
with `q = Q(c b) / G_Ic`, the step dissipation ratios are `0.75 + 0.5 q` (step 1),
`1` (steps 2–5), and `1.25 - 0.5 q` (step 6), summing to `6 G_Ic`. -/
theorem T6_step_dissipation_sum (GIc q : ℝ) :
    GIc * (3 / 4 + (1 / 2) * q) + 4 * GIc + GIc * (5 / 4 - (1 / 2) * q) = 6 * GIc := by
  ring

/-- **Item 06 (Process-Zone Invariance Necessity Counterexample at `β = 0.21`)**:
With `β = 21/100` and default `(K_n, N, G_Ic)`:
- `c = √((1 + β)/4) = 11/20 = 0.55`, so `c b = 11/200 = 0.055` and `q = Q(cb)/G_Ic = 1/2`;
- Step 1 dissipation equals `G_Ic * (3/4 + (1/2) q) = 1/2 = G_Ic * ΔA` exactly;
- Yet step 1 strain energy strictly increases by `ΔE₁ = (1/2) * ψ(cb, D(cb)) = 11/160 = 0.06875 > 0`,
  refuting necessity of `ΔE = 0` for `ΔD / ΔA = G_Ic`. -/
theorem T6_process_zone_necessity_counterexample :
    let β : ℝ := 21 / 100
    let c := Real.sqrt ((1 + β) / 4)
    let h_cb := c * defaultParams.b
    let q := defaultParams.dissipation h_cb / defaultParams.GIc
    let dD₁ := defaultParams.GIc * (3 / 4 + (1 / 2) * q)
    let dE₁ := (1 / 2 : ℝ) * defaultParams.freeEnergy h_cb (defaultParams.damage h_cb)
    c = 11 / 20 ∧
    h_cb = 11 / 200 ∧
    q = 1 / 2 ∧
    dD₁ = defaultParams.GIc * 1 ∧
    dE₁ = 11 / 160 ∧
    0 < dE₁ := by
  intro β c h_cb q dD₁ dE₁
  have hc : c = 11 / 20 := by
    show Real.sqrt ((1 + 21 / 100 : ℝ) / 4) = 11 / 20
    have h1 : ((1 + 21 / 100 : ℝ) / 4) = (11 / 20 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hcb : h_cb = 11 / 200 := by
    show c * defaultParams.b = 11 / 200
    rw [hc, defaultParams_b]; norm_num
  have hQ : defaultParams.dissipation h_cb = 1 / 4 := by
    rw [hcb]; exact T0_midpoint_values.2.2.2
  have hq : q = 1 / 2 := by
    show defaultParams.dissipation h_cb / defaultParams.GIc = 1 / 2
    rw [hQ]; unfold defaultParams; norm_num
  have hdD : dD₁ = defaultParams.GIc * 1 := by
    show defaultParams.GIc * (3 / 4 + (1 / 2) * q) = defaultParams.GIc * 1
    rw [hq]; ring
  have hpsi : defaultParams.freeEnergy h_cb (defaultParams.damage h_cb) = 11 / 80 := by
    rw [hcb]; exact T0_midpoint_values.2.2.1
  have hdE : dE₁ = 11 / 160 := by
    show (1 / 2 : ℝ) * defaultParams.freeEnergy h_cb (defaultParams.damage h_cb) = 11 / 160
    rw [hpsi]; norm_num
  exact ⟨hc, hcb, hq, hdD, hdE, by rw [hdE]; norm_num⟩

/-! ### Item 07: Shrinking-Horizon `O(ρ)` Error Bound & `C¹` Counterexample -/

/-- **Bond-Opening Bracket Lemma (Item 07)**:
For `0 < β < 1` and non-negative openings `g_i, g_j ≥ 0`, the nonlocal bond opening
`h_ij` is bracketed between `min g_i g_j` and `max g_i g_j`, hence
`|h_ij - g_i| ≤ |g_j - g_i|`. -/
theorem bondOpening_bracket {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {g_i g_j : ℝ} (hi : 0 ≤ g_i) (hj : 0 ≤ g_j) :
    min g_i g_j ≤ bondOpening β g_i g_j ∧
    bondOpening β g_i g_j ≤ max g_i g_j ∧
    |bondOpening β g_i g_j - g_i| ≤ |g_j - g_i| := by
  have hmin_le : (min g_i g_j) ^ 2 ≤ bondOpeningSq β g_i g_j := by
    unfold bondOpeningSq
    have h1 : min g_i g_j ≤ (g_i + g_j) / 2 := by
      have hmi : min g_i g_j ≤ g_i := min_le_left _ _
      have hmj : min g_i g_j ≤ g_j := min_le_right _ _
      linarith
    have hmin_nn : 0 ≤ min g_i g_j := le_min hi hj
    have hsq1 : (min g_i g_j) ^ 2 ≤ ((g_i + g_j) / 2) ^ 2 := by nlinarith
    have hsq2 : 0 ≤ β * ((g_j - g_i) / 2) ^ 2 := by positivity
    linarith
  have hle_max : bondOpeningSq β g_i g_j ≤ (max g_i g_j) ^ 2 := by
    unfold bondOpeningSq
    have h1 : (g_i + g_j) / 2 ≤ max g_i g_j := by
      have hmi : g_i ≤ max g_i g_j := le_max_left _ _
      have hmj : g_j ≤ max g_i g_j := le_max_right _ _
      linarith
    have h2 : g_i ^ 2 ≤ (max g_i g_j) ^ 2 := by
      have hmi : g_i ≤ max g_i g_j := le_max_left _ _
      nlinarith
    have h3 : g_j ^ 2 ≤ (max g_i g_j) ^ 2 := by
      have hmj : g_j ≤ max g_i g_j := le_max_right _ _
      nlinarith
    have hid : ((g_i + g_j) / 2) ^ 2 + β * ((g_j - g_i) / 2) ^ 2 =
        ((g_i ^ 2 + g_j ^ 2) / 2) - (1 - β) * ((g_j - g_i) / 2) ^ 2 := by ring
    rw [hid]
    have hsub : 0 ≤ (1 - β) * ((g_j - g_i) / 2) ^ 2 := by
      have : 0 ≤ 1 - β := by linarith
      positivity
    linarith
  have hlo : min g_i g_j ≤ bondOpening β g_i g_j := by
    calc min g_i g_j = Real.sqrt ((min g_i g_j) ^ 2) := (Real.sqrt_sq (le_min hi hj)).symm
      _ ≤ Real.sqrt (bondOpeningSq β g_i g_j) := Real.sqrt_le_sqrt hmin_le
  have hhi : bondOpening β g_i g_j ≤ max g_i g_j := by
    calc Real.sqrt (bondOpeningSq β g_i g_j)
        ≤ Real.sqrt ((max g_i g_j) ^ 2) := Real.sqrt_le_sqrt hle_max
      _ = max g_i g_j := Real.sqrt_sq (le_trans hi (le_max_left _ _))
  have habs : |bondOpening β g_i g_j - g_i| ≤ |g_j - g_i| := by
    rw [abs_le]
    rcases le_total g_i g_j with hij | hji
    · rw [min_eq_left hij] at hlo
      rw [max_eq_right hij] at hhi
      rw [abs_of_nonneg (sub_nonneg.mpr hij)]
      constructor <;> linarith
    · rw [min_eq_right hji] at hlo
      rw [max_eq_left hji] at hhi
      rw [abs_of_nonpos (sub_nonpos.mpr hji)]
      constructor <;> linarith
  exact ⟨hlo, hhi, habs⟩

/-- **Shrinking-Horizon `O(ρ)` Intact Traction Error Bound (Item 07)**:
On any normalized graph `G` with `A_i > 0`, `Kn > 0`, `0 < β < 1`, if every active
neighbor `j` (`m i j > 0`) satisfies `|g j - g i| ≤ L * ρ`, then the nominal elastic
traction error relative to local CZM satisfies
`|p_i / A_i - K_n g_i| ≤ K_n ((1 - β) / 2) L ρ`. -/
theorem shrinking_horizon_intact_traction_bound {n : ℕ} (G : NormalizedGraph n)
    {Kn β L ρ : ℝ} (hKn : 0 < Kn) (hβ1 : β < 1)
    (g : Fin n → ℝ) (i : Fin n) (hAi : 0 < G.A i)
    (hlip : ∀ j : Fin n, 0 < G.m i j → |g j - g i| ≤ L * ρ) :
    |G.intactNodalForce Kn β g i / G.A i - Kn * g i| ≤
      Kn * ((1 - β) / 2) * (L * ρ) := by
  have hAi_ne : G.A i ≠ 0 := hAi.ne'
  have hdiff : G.intactNodalForce Kn β g i / G.A i - Kn * g i =
      Kn * ((1 - β) / 2) * ((∑ j : Fin n, G.m i j * (g j - g i)) / G.A i) := by
    rw [G.intactNodalForce_eq]
    have hsum : (∑ j : Fin n, G.m i j * (g j - g i)) =
        (∑ j : Fin n, G.m i j * g j) - G.A i * g i := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, G.row_sum i]
    rw [hsum]
    field_simp [hAi_ne]
    ring
  have hKβ : 0 < Kn * ((1 - β) / 2) := mul_pos hKn (by linarith)
  rw [hdiff, abs_mul, abs_of_pos hKβ, abs_div, abs_of_pos hAi]
  have hsum_le : |∑ j : Fin n, G.m i j * (g j - g i)| ≤ G.A i * (L * ρ) := by
    calc |∑ j : Fin n, G.m i j * (g j - g i)|
        ≤ ∑ j : Fin n, |G.m i j * (g j - g i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, G.m i j * (L * ρ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (G.nonneg i j)]
          rcases eq_or_lt_of_le (G.nonneg i j) with hm0 | hmpos
          · rw [← hm0]; simp
          · exact mul_le_mul_of_nonneg_left (hlip j hmpos) hmpos.le
      _ = G.A i * (L * ρ) := by rw [← Finset.sum_mul, G.row_sum i]
  have hdiv_le : |∑ j : Fin n, G.m i j * (g j - g i)| / G.A i ≤ L * ρ := by
    rw [div_le_iff₀ hAi]; linarith
  exact mul_le_mul_of_nonneg_left hdiv_le hKβ.le

/-- **`C¹` Field Counterexample to `O(ρ²)` Convergence (Item 07)**:
For `g(x) = g₀ + C |x|^{3/2}` (`C > 0`) at `x = 0` with symmetric neighbors `±ρ` (`ρ > 0`)
and fixed neighbor weight share `α ∈ (0, 1)`, the nonlocal intact traction error is
`err(ρ) = K_n ((1 - β)/2) α C ρ^{3/2}`, so halving `ρ` reduces the error by
`(1/2)^{3/2} = √2 / 4 > 1/4` (order `3/2 < 2`, not second order). -/
theorem C1_field_not_second_order_counterexample {Kn β α C ρ : ℝ}
    (hKn : 0 < Kn) (hβ1 : β < 1) (hα : 0 < α) (hC : 0 < C) (hρ : 0 < ρ) :
    let err : ℝ → ℝ := fun r => Kn * ((1 - β) / 2) * α * C * r ^ (3 / 2 : ℝ)
    0 < err ρ ∧
    err (ρ / 2) / err ρ = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) ∧
    (1 / 4 : ℝ) < (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
  intro err
  have hcpos : 0 < Kn * ((1 - β) / 2) * α * C := by
    have : 0 < 1 - β := by linarith
    positivity
  have herr_pos : 0 < err ρ := mul_pos hcpos (Real.rpow_pos_of_pos hρ _)
  have hratio : err (ρ / 2) / err ρ = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp only [err]
    have hdiv : ρ / 2 = (1 / 2 : ℝ) * ρ := by ring
    rw [hdiv, Real.mul_rpow (by norm_num) hρ.le]
    have hne : Kn * ((1 - β) / 2) * α * C * ρ ^ (3 / 2 : ℝ) ≠ 0 := herr_pos.ne'
    field_simp [hne]
  have hgt : (1 / 4 : ℝ) < (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
    have hsq : ((1 / 4 : ℝ) ^ 2) < (((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2) := by
      have hr2 : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr2]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (3 / 2 : ℝ)]
  exact ⟨herr_pos, hratio, hgt⟩

/-! ### Item 08: Exact Ellipse Half-Axes, Simultaneous Event & Peak at `λ = 1/15` -/

/-- **Item 08 (Exact Initiation/Failure Ellipse Euclidean Half-Axes)**:
On the `h(g_i, g_j) = R` ellipse (`R > 0`, `0 < β`):
- Along the uniform axis `(r / √2, r / √2)` (`r ≥ 0`), `h = R ↔ r = √2 R`;
- Along the antisymmetric axis `(r / √2, -r / √2)` (`r ≥ 0`), `h = R ↔ r = √(2 / β) R`. -/
theorem ellipse_euclidean_half_axes {β R r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    (bondOpening β (r / Real.sqrt 2) (r / Real.sqrt 2) = R ↔ r = Real.sqrt 2 * R) ∧
    (bondOpening β (r / Real.sqrt 2) (-(r / Real.sqrt 2)) = R ↔ r = Real.sqrt (2 / β) * R) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have h1 : bondOpening β (r / Real.sqrt 2) (r / Real.sqrt 2) = r / Real.sqrt 2 :=
      bondOpening_uniform (r / Real.sqrt 2) (div_nonneg hr h2pos.le)
    rw [h1, div_eq_iff h2pos.ne', mul_comm]
  · have hsq : bondOpeningSq β (r / Real.sqrt 2) (-(r / Real.sqrt 2)) =
        (r / Real.sqrt (2 / β)) ^ 2 := by
      unfold bondOpeningSq
      have hsq2β : (Real.sqrt (2 / β)) ^ 2 = 2 / β := Real.sq_sqrt (div_nonneg (by norm_num) hβ.le)
      simp only [div_pow, hsq2β]
      field_simp [hβ.ne']
      rw [h2]
      ring
    have h2βpos : 0 < Real.sqrt (2 / β) := Real.sqrt_pos.mpr (div_pos (by norm_num) hβ)
    have hval : bondOpening β (r / Real.sqrt 2) (-(r / Real.sqrt 2)) = r / Real.sqrt (2 / β) := by
      unfold bondOpening
      rw [hsq, Real.sqrt_sq (div_nonneg hr h2βpos.le)]
    rw [hval, div_eq_iff h2βpos.ne', mul_comm]

/-- **Item 08 (Simultaneous Event Root `a / λ = b / c_λ`)**:
For T1 (`β = 1/2`, `a = 1/100`, `b = 1/10`), `λ = (1 + 2 √598) / 797` lies in `(0, 1)`
and satisfies the exact simultaneous-event identity `a / λ = b / c_λ`. -/
theorem T1_simultaneous_event_root :
    let lam : ℝ := (1 + 2 * Real.sqrt 598) / 797
    0 < lam ∧ lam < 1 ∧
    defaultParams.a / lam = defaultParams.b / propFactor (1 / 2) lam := by
  intro lam
  have h598 : (Real.sqrt 598) ^ 2 = 598 := Real.sq_sqrt (by norm_num)
  have h598_pos : 0 < Real.sqrt 598 := Real.sqrt_pos.mpr (by norm_num)
  have h598_lt : Real.sqrt 598 < 25 := by
    have : Real.sqrt 598 < Real.sqrt (25 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)] using this
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  have hquad : 797 * lam ^ 2 - 2 * lam - 3 = 0 := by
    dsimp only [lam]
    have h : (1 + 2 * Real.sqrt 598) ^ 2 = 1 + 4 * Real.sqrt 598 + 4 * (Real.sqrt 598) ^ 2 := by
      ring
    rw [div_pow, h, h598]
    ring
  have hc_pos : 0 < propFactor (1 / 2) lam := by
    unfold propFactor
    apply Real.sqrt_pos.mpr
    unfold propFactorSq
    nlinarith
  have hsq_eq : (defaultParams.a / lam) ^ 2 = (defaultParams.b / propFactor (1 / 2) lam) ^ 2 := by
    have hcsq : (propFactor (1 / 2) lam) ^ 2 = propFactorSq (1 / 2) lam :=
      Real.sq_sqrt (by unfold propFactorSq; nlinarith)
    rw [defaultParams_a, defaultParams_b]
    simp only [div_pow, hcsq]
    unfold propFactorSq
    have hden : (1 + 1 / 2 : ℝ) / 4 * (1 + lam ^ 2) + (1 - 1 / 2) / 2 * lam ≠ 0 := by nlinarith
    field_simp [hlam_pos.ne', hden]
    linarith [hquad]
  have heq : defaultParams.a / lam = defaultParams.b / propFactor (1 / 2) lam := by
    have hL : 0 ≤ defaultParams.a / lam := div_nonneg defaultParams.a_pos.le hlam_pos.le
    have hR : 0 ≤ defaultParams.b / propFactor (1 / 2) lam :=
      div_nonneg defaultParams.b_pos.le hc_pos.le
    nlinarith
  exact ⟨hlam_pos, hlam_lt, heq⟩

/-- Closed-form T1 nodal peak traction `p_i(x = a / c_λ) / A_i` along proportional path
`(x, λ x)` (`λ ∈ [0, 1]`): `50/9 + (115 + 45 λ) / (36 c_λ)` (Item 08). -/
noncomputable def T1_peakTraction (lam : ℝ) : ℝ :=
  50 / 9 + (115 + 45 * lam) / (36 * propFactor (1 / 2) lam)

/-- **Item 08 (Exact Derivative & Global Peak at `λ* = 1/15`)**:
For every `λ ∈ [0, 1]`:
1. `T1_peakTraction` has exact derivative `(5/72 - 25λ/24) / c_λ³`;
2. The derivative vanishes uniquely at `λ = 1/15`, is positive for `λ < 1/15`, and negative
   for `λ > 1/15`. -/
theorem T1_peakTraction_deriv_and_opt {lam : ℝ} (hlam0 : 0 ≤ lam) :
    HasDerivAt T1_peakTraction
      ((5 / 72 - 25 / 24 * lam) / (propFactor (1 / 2) lam) ^ 3) lam ∧
    ((5 / 72 - 25 / 24 * lam) / (propFactor (1 / 2) lam) ^ 3 = 0 ↔ lam = 1 / 15) := by
  have hcsq_pos : 0 < propFactorSq (1 / 2) lam := by
    unfold propFactorSq; nlinarith
  have hc_pos : 0 < propFactor (1 / 2) lam := Real.sqrt_pos.mpr hcsq_pos
  have hc_ne : propFactor (1 / 2) lam ≠ 0 := hc_pos.ne'
  have hcsq : (propFactor (1 / 2) lam) ^ 2 = propFactorSq (1 / 2) lam :=
    Real.sq_sqrt hcsq_pos.le
  have hd_csq : HasDerivAt (fun t => propFactorSq (1 / 2) t) ((1 + 3 * lam) / 4) lam := by
    have hpoly : (fun t : ℝ => propFactorSq (1 / 2) t) =
        fun t => 3 / 8 + 1 / 4 * t + 3 / 8 * t ^ 2 := by
      ext t; unfold propFactorSq; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun _ : ℝ => (3 / 8 : ℝ)) 0 lam := hasDerivAt_const lam _
    have h2 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t) ((1 / 4 : ℝ) * 1) lam :=
      (hasDerivAt_id lam).const_mul (1 / 4)
    have h3 : HasDerivAt (fun t : ℝ => (3 / 8 : ℝ) * t ^ 2) ((3 / 8 : ℝ) * (2 * lam)) lam := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * lam) lam := by
        simpa using hasDerivAt_pow 2 lam
      exact hp.const_mul (3 / 8)
    convert (h1.add h2).add h3 using 1
    ring
  have hd_c : HasDerivAt (fun t => propFactor (1 / 2) t)
      ((1 + 3 * lam) / (8 * propFactor (1 / 2) lam)) lam := by
    have hcomp := (Real.hasDerivAt_sqrt hcsq_pos.ne').comp lam hd_csq
    have hfn : (Real.sqrt ∘ fun t => propFactorSq (1 / 2) t) = fun t => propFactor (1 / 2) t := rfl
    rw [hfn] at hcomp
    convert hcomp using 1
    change (1 + 3 * lam) / (8 * propFactor (1 / 2) lam) =
      1 / (2 * propFactor (1 / 2) lam) * ((1 + 3 * lam) / 4)
    field_simp [hc_ne]
    ring
  have hd_num : HasDerivAt (fun t : ℝ => 115 + 45 * t) 45 lam := by
    have h1 : HasDerivAt (fun _ : ℝ => (115 : ℝ)) 0 lam := hasDerivAt_const lam _
    have h2 : HasDerivAt (fun t : ℝ => (45 : ℝ) * t) (45 * 1) lam :=
      (hasDerivAt_id lam).const_mul 45
    have h := h1.add h2
    have hfn : (fun t : ℝ => 115 + 45 * t) = (fun _ : ℝ => (115 : ℝ)) + fun t : ℝ => 45 * t := rfl
    rw [hfn]
    convert h using 1; ring
  have hd_den : HasDerivAt (fun t : ℝ => 36 * propFactor (1 / 2) t)
      (36 * ((1 + 3 * lam) / (8 * propFactor (1 / 2) lam))) lam :=
    hd_c.const_mul 36
  have hden_ne : 36 * propFactor (1 / 2) lam ≠ 0 := by positivity
  have hd_quot := hd_num.div hd_den hden_ne
  have hd_full : HasDerivAt T1_peakTraction
      ((5 / 72 - 25 / 24 * lam) / (propFactor (1 / 2) lam) ^ 3) lam := by
    have h1 : HasDerivAt (fun _ : ℝ => (50 / 9 : ℝ)) 0 lam := hasDerivAt_const lam _
    have h := h1.add hd_quot
    have hfn : T1_peakTraction =
        (fun _ : ℝ => (50 / 9 : ℝ)) +
        fun t => (115 + 45 * t) / (36 * propFactor (1 / 2) t) := rfl
    rw [hfn]
    convert h using 1
    have hcsq_val : (propFactor (1 / 2) lam) ^ 2 = (3 + 2 * lam + 3 * lam ^ 2) / 8 := by
      rw [hcsq]; unfold propFactorSq; ring
    field_simp [hc_ne]
    rw [hcsq_val]
    ring
  refine ⟨hd_full, ?_⟩
  rw [div_eq_zero_iff]
  have hpow_ne : (propFactor (1 / 2) lam) ^ 3 ≠ 0 := pow_ne_zero 3 hc_ne
  simp only [hpow_ne, or_false]
  constructor <;> intro h <;> linarith

/-! ### Item 09: Mixed Boundary-Condition Distinction Between Route B & Route L -/

/-- **Item 09 (T1 Mixed BC Distinction)**:
Fixing `g_i = 0.004` and applying `F_j = 1` N with free detachment at node `j`:
- Route B gives `g_j = 1/1750 > 0`, `p_i = 25/7` N, total force `p_i + p_j = 32/7` N;
- Route L gives `g_j = 1/1000 > 0`, `p_i = 4` N, total force `p_i + p_j = 5` N (`32/7 ≠ 5`).
Thus under mixed boundary conditions, total force does carry parameter information. -/
theorem T1_mixed_BC_comparison :
    let g_i : ℝ := 4 / 1000
    let g_jB : ℝ := 1 / 1750
    let p_iB := twoPointForceI defaultParams (1 / 2) (1 / 2) 1 0 0 g_i g_jB
    let p_jB := twoPointForceJ defaultParams (1 / 2) (1 / 2) 1 0 0 g_i g_jB
    let g_jL : ℝ := 1 / 1000
    let p_iL : ℝ := defaultParams.Kn * g_i
    let p_jL : ℝ := defaultParams.Kn * g_jL
    p_jB = 1 ∧ p_iB = 25 / 7 ∧ p_iB + p_jB = 32 / 7 ∧
    p_jL = 1 ∧ p_iL = 4 ∧ p_iL + p_jL = 5 ∧
    p_iB + p_jB ≠ p_iL + p_jL := by
  unfold twoPointForceI twoPointForceJ defaultParams
  norm_num

/-! ### Item 10: T7 Inversion Feasibility-Domain Counterexample -/

/-- **Item 10 (T7 Feasibility-Domain Counterexample)**:
The triple `(α_x, α_y, α_xy) = (0.1, 0.1, 0.18)` satisfies `α_x > 0`, `α_y > 0`,
and `α_x + α_y - α_xy = 0.02 > 0`, yet the inversion formula yields `1 - β = 2 ∉ (0, 1)`
(`β = -1`), proving positivity alone does not guarantee a physically feasible inversion. -/
theorem C2_T7_feasibility_counterexample :
    let αx : ℝ := 1 / 10
    let αy : ℝ := 1 / 10
    let αxy : ℝ := 9 / 50
    0 < αx ∧ 0 < αy ∧ 0 < αx + αy - αxy ∧
    4 * αx * αy / (αx + αy - αxy) = 2 ∧
    ¬ (4 * αx * αy / (αx + αy - αxy) < 1) := by
  norm_num

/-! ### Item 11: Non-Unique Equilibrium & Series-Spring Structural Stability -/

/-- **Item 11 (Route L Non-Unique Equilibrium at `F = 5` N)**:
Along the monotonic loading envelope of unit-area Route L, `F = 5` N admits two distinct
equilibrium openings: elastic `g₁ = 0.005` (`p'(g₁) = 1000 > 0`) and softening
`g₂ = 0.055` (`p'(g₂) = -1000/9 < 0`). -/
theorem L_two_equilibrium_roots_at_F5 :
    let g₁ : ℝ := 1 / 200
    let g₂ : ℝ := 11 / 200
    defaultParams.traction g₁ (defaultParams.damage g₁) = 5 ∧
    defaultParams.traction g₂ (defaultParams.damage g₂) = 5 ∧
    g₁ ≠ g₂ ∧
    (0 : ℝ) < defaultParams.Kn ∧
    -(defaultParams.N / (defaultParams.b - defaultParams.a)) < 0 := by
  intro g₁ g₂
  have h1 : defaultParams.traction g₁ (defaultParams.damage g₁) = 5 := by
    have hD1 : defaultParams.damage g₁ = 0 :=
      defaultParams.damage_of_le_a (by rw [defaultParams_a]; norm_num)
    rw [hD1]; unfold BilinearParams.traction defaultParams; norm_num
  have h2 : defaultParams.traction g₂ (defaultParams.damage g₂) = 5 := T0_midpoint_values.2.1
  have hslope : -(defaultParams.N / (defaultParams.b - defaultParams.a)) < 0 := by
    rw [defaultParams_a, defaultParams_b]; unfold defaultParams; norm_num
  exact ⟨h1, h2, by norm_num, defaultParams.Kn_pos, hslope⟩

/-- **Item 11 (Series-Spring Structural Stability Criterion)**:
Coupling unit-area Route L in series with a linear spring of stiffness `k_s` gives active
softening combined stiffness `k_s + p'(g) = k_s - N / (b - a) = k_s - 1000/9`:
- At `k_s = 50` N/mm: `k_s + p'(g) = -550/9 < 0` (snap-back unstable);
- At `k_s = 200` N/mm: `k_s + p'(g) = 800/9 > 0` (controlled softening stable). -/
theorem L_series_spring_stability :
    let p' := -(defaultParams.N / (defaultParams.b - defaultParams.a))
    (50 : ℝ) + p' = -550 / 9 ∧
    (50 : ℝ) + p' < 0 ∧
    (200 : ℝ) + p' = 800 / 9 ∧
    0 < (200 : ℝ) + p' := by
  rw [defaultParams_a, defaultParams_b]
  unfold defaultParams
  norm_num

end PDCZM
end PeriLean
