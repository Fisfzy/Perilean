import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace PeriLean
namespace PDCZM

/-!
# Scalar Bilinear CZM Constitutive Law & Ideal Brittle Reference (第 0 / 2.1 节与 T0)

This module formalizes the scalar Mode-I bilinear cohesive zone constitutive law (Route L)
and the ideal elastic-brittle fracture reference (Route R):
- Characteristic openings `a = N / K_n` and `b = 2 G_{Ic} / N`, with well-posedness equivalence
  `b > a ↔ G_{Ic} > N² / (2 K_n)`.
- Bilinear envelope area identity `1/2 · N · a + 1/2 · N · (b - a) = G_{Ic}`.
- Irreversible damage `D(H)` and cumulative dissipation `Q(H)`, bounds `0 ≤ D(H) ≤ 1`,
  monotonicity, and non-negativity of incremental dissipation `ΔQ = Q(H_new) - Q(H_old) ≥ 0`.
- Free energy `ψ(h, D) = 1/2 (1 - D) K_n h²`, traction `t = (1 - D) K_n h`,
  damage driving force `Y = 1/2 K_n h²`, and secant unloading consistency.
- Exact dissipation rate identity `HasDerivAt D (a b / ((b - a) H²)) H` and
  `Y(H) · D'(H) = G_{Ic} / (b - a) = Q'(H)` for `a < H < b`.
- Strict discrepancy `G_{Ic} · D(H) - Q(H) = G_{Ic} (H - a)(b - H) / (H (b - a)) > 0`
  for `a < H < b` (disproving `Q = G_{Ic} D`).
- Ideal elastic-brittle reference (Route R): `h_c = √(2 G_{Ic} / K_n)`, `t_c = √(2 K_n G_{Ic})`,
  proving `a < h_c < b` and `t_c > N` whenever `b > a`.
- Exact T0 default-parameter evaluations (`K_n = 1000`, `N = 10`, `G_{Ic} = 0.5`) and
  degenerate check (`G_{Ic} = 0.05 ⇒ b = a`).
-/

/-- Mode-I bilinear cohesive zone material parameters `(K_n, N, G_{Ic})`. -/
structure BilinearParams where
  Kn : ℝ
  N : ℝ
  GIc : ℝ
  Kn_pos : 0 < Kn
  N_pos : 0 < N
  GIc_pos : 0 < GIc
  softening : N ^ 2 / (2 * Kn) < GIc

namespace BilinearParams

/-- Crack initiation opening `a = N / K_n`. -/
noncomputable def a (p : BilinearParams) : ℝ := p.N / p.Kn

/-- Complete failure opening `b = 2 G_{Ic} / N`. -/
noncomputable def b (p : BilinearParams) : ℝ := 2 * p.GIc / p.N

theorem a_pos (p : BilinearParams) : 0 < p.a :=
  div_pos p.N_pos p.Kn_pos

theorem b_pos (p : BilinearParams) : 0 < p.b :=
  div_pos (mul_pos (by norm_num) p.GIc_pos) p.N_pos

/-- Equivalence of bilinear softening existence `b > a ↔ G_{Ic} > N² / (2 K_n)` (eq. 0-3). -/
theorem a_lt_b_iff (Kn N GIc : ℝ) (hKn : 0 < Kn) (hN : 0 < N) :
    N / Kn < 2 * GIc / N ↔ N ^ 2 / (2 * Kn) < GIc := by
  rw [div_lt_div_iff₀ hKn hN, div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hKn)]
  constructor <;> intro h <;> nlinarith

theorem a_lt_b (p : BilinearParams) : p.a < p.b :=
  (a_lt_b_iff p.Kn p.N p.GIc p.Kn_pos p.N_pos).2 p.softening

theorem b_sub_a_pos (p : BilinearParams) : 0 < p.b - p.a :=
  sub_pos.mpr p.a_lt_b

theorem Kn_mul_a (p : BilinearParams) : p.Kn * p.a = p.N := by
  unfold a
  field_simp [p.Kn_pos.ne']

theorem N_mul_b (p : BilinearParams) : p.N * p.b = 2 * p.GIc := by
  unfold b
  field_simp [p.N_pos.ne']

theorem Kn_mul_a_mul_b (p : BilinearParams) : p.Kn * p.a * p.b = 2 * p.GIc := by
  rw [p.Kn_mul_a, p.N_mul_b]

/-- Bilinear envelope total area equals `G_{Ic}`:
`1/2 · N · a + 1/2 · N · (b - a) = 1/2 · N · b = G_{Ic}`. -/
theorem envelope_area_eq_GIc (p : BilinearParams) :
    (1 / 2 : ℝ) * p.N * p.a + (1 / 2 : ℝ) * p.N * (p.b - p.a) = p.GIc := by
  have hNb := p.N_mul_b
  linarith

/-- Irreversible bilinear damage variable `D(H)` (eq. 0-4). -/
noncomputable def damage (p : BilinearParams) (H : ℝ) : ℝ :=
  if H ≤ p.a then 0
  else if H < p.b then p.b * (H - p.a) / (H * (p.b - p.a))
  else 1

/-- Cumulative irreversible dissipation per unit area `Q(H)` (eq. 0-6). -/
noncomputable def dissipation (p : BilinearParams) (H : ℝ) : ℝ :=
  p.GIc * (min p.b (max p.a H) - p.a) / (p.b - p.a)

/-- Recoverable Helmholtz free energy density `ψ(h, D) = 1/2 (1 - D) K_n h²`. -/
noncomputable def freeEnergy (p : BilinearParams) (h D : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - D) * p.Kn * h ^ 2

/-- Cohesive traction `t(h, D) = ∂ψ/∂h|_D = (1 - D) K_n h`. -/
noncomputable def traction (p : BilinearParams) (h D : ℝ) : ℝ :=
  (1 - D) * p.Kn * h

/-- Thermodynamic damage driving force `Y(h) = -∂ψ/∂D = 1/2 K_n h²`. -/
noncomputable def drivingForce (p : BilinearParams) (h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.Kn * h ^ 2

/-- Bilinear softening envelope traction `N (b - h) / (b - a)`. -/
noncomputable def softeningEnvelope (p : BilinearParams) (h : ℝ) : ℝ :=
  p.N * (p.b - h) / (p.b - p.a)

theorem damage_of_le_a (p : BilinearParams) {H : ℝ} (hH : H ≤ p.a) :
    p.damage H = 0 := by
  simp [damage, hH]

theorem damage_of_ge_b (p : BilinearParams) {H : ℝ} (hH : p.b ≤ H) :
    p.damage H = 1 := by
  have h1 : ¬ H ≤ p.a := not_le.mpr (lt_of_lt_of_le p.a_lt_b hH)
  have h2 : ¬ H < p.b := not_lt.mpr hH
  simp [damage, h1, h2]

theorem damage_of_mem_Ioo (p : BilinearParams) {H : ℝ} (ha : p.a < H) (hb : H < p.b) :
    p.damage H = p.b * (H - p.a) / (H * (p.b - p.a)) := by
  have h1 : ¬ H ≤ p.a := not_le.mpr ha
  simp [damage, h1, hb]

theorem one_sub_damage_of_mem_Ioo (p : BilinearParams) {H : ℝ} (ha : p.a < H) (hb : H < p.b) :
    1 - p.damage H = p.a * (p.b - H) / (H * (p.b - p.a)) := by
  rw [p.damage_of_mem_Ioo ha hb]
  have hH : H ≠ 0 := (lt_trans p.a_pos ha).ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  field_simp [hH, hba]
  ring

theorem damage_nonneg (p : BilinearParams) (H : ℝ) : 0 ≤ p.damage H := by
  unfold damage
  split_ifs with h1 h2
  · exact le_rfl
  · have ha : p.a < H := not_le.mp h1
    have hH : 0 < H := lt_trans p.a_pos ha
    exact div_nonneg (mul_nonneg p.b_pos.le (sub_nonneg.mpr ha.le))
      (mul_nonneg hH.le p.b_sub_a_pos.le)
  · norm_num

theorem damage_le_one (p : BilinearParams) (H : ℝ) : p.damage H ≤ 1 := by
  unfold damage
  split_ifs with h1 h2
  · norm_num
  · have ha : p.a < H := not_le.mp h1
    have hH : 0 < H := lt_trans p.a_pos ha
    rw [div_le_one (mul_pos hH p.b_sub_a_pos)]
    nlinarith [p.a_pos, h2]
  · exact le_rfl

/-- Monotonicity of damage `H₁ ≤ H₂ → D(H₁) ≤ D(H₂)` (irreversibility). -/
theorem damage_mono (p : BilinearParams) {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) :
    p.damage H₁ ≤ p.damage H₂ := by
  by_cases h1a : H₁ ≤ p.a
  · rw [p.damage_of_le_a h1a]; exact p.damage_nonneg H₂
  · by_cases h2b : p.b ≤ H₂
    · rw [p.damage_of_ge_b h2b]; exact p.damage_le_one H₁
    · push Not at h1a h2b
      have h1b : H₁ < p.b := lt_of_le_of_lt h h2b
      have h2a : p.a < H₂ := lt_of_lt_of_le h1a h
      rw [p.damage_of_mem_Ioo h1a h1b, p.damage_of_mem_Ioo h2a h2b]
      have hH1 : 0 < H₁ := lt_trans p.a_pos h1a
      have hH2 : 0 < H₂ := lt_trans p.a_pos h2a
      rw [div_le_div_iff₀ (mul_pos hH1 p.b_sub_a_pos) (mul_pos hH2 p.b_sub_a_pos)]
      have hdiff : p.b * (H₂ - p.a) * (H₁ * (p.b - p.a)) -
          p.b * (H₁ - p.a) * (H₂ * (p.b - p.a)) =
          p.b * p.a * (p.b - p.a) * (H₂ - H₁) := by ring
      have hpos : 0 ≤ p.b * p.a * (p.b - p.a) * (H₂ - H₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg p.b_pos.le p.a_pos.le) p.b_sub_a_pos.le)
          (sub_nonneg.mpr h)
      linarith

/-- Secant unloading consistency: on the softening branch `a < H < b`,
`(1 - D(H)) K_n H = N (b - H) / (b - a)`. -/
theorem traction_eq_softeningEnvelope (p : BilinearParams) {H : ℝ} (ha : p.a < H) (hb : H < p.b) :
    p.traction H (p.damage H) = p.softeningEnvelope H := by
  unfold traction softeningEnvelope
  rw [p.one_sub_damage_of_mem_Ioo ha hb]
  have hH : H ≠ 0 := (lt_trans p.a_pos ha).ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  have hKna : p.Kn * p.a = p.N := p.Kn_mul_a
  field_simp [hH, hba]
  nlinarith [hKna]

/-- `Q(H) = 0` for `H ≤ a`. -/
theorem dissipation_of_le_a (p : BilinearParams) {H : ℝ} (hH : H ≤ p.a) :
    p.dissipation H = 0 := by
  unfold dissipation
  rw [max_eq_left hH, min_eq_right p.a_lt_b.le]
  simp

/-- `Q(H) = G_{Ic}` for `H ≥ b`. -/
theorem dissipation_of_ge_b (p : BilinearParams) {H : ℝ} (hH : p.b ≤ H) :
    p.dissipation H = p.GIc := by
  unfold dissipation
  have haH : p.a ≤ H := le_trans p.a_lt_b.le hH
  rw [max_eq_right haH, min_eq_left hH]
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  field_simp [hba]

/-- Linear formula for `Q(H)` on `a ≤ H ≤ b`. -/
theorem dissipation_of_mem_Icc (p : BilinearParams) {H : ℝ} (ha : p.a ≤ H) (hb : H ≤ p.b) :
    p.dissipation H = p.GIc * (H - p.a) / (p.b - p.a) := by
  unfold dissipation
  rw [max_eq_right ha, min_eq_right hb]

/-- Monotonicity of cumulative dissipation `H₁ ≤ H₂ → Q(H₁) ≤ Q(H₂)`. -/
theorem dissipation_mono (p : BilinearParams) {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) :
    p.dissipation H₁ ≤ p.dissipation H₂ := by
  unfold dissipation
  have hba : 0 < p.b - p.a := p.b_sub_a_pos
  apply div_le_div_of_nonneg_right _ hba.le
  apply mul_le_mul_of_nonneg_left _ p.GIc_pos.le
  have hmin : min p.b (max p.a H₁) ≤ min p.b (max p.a H₂) :=
    min_le_min_left p.b (max_le_max_left p.a h)
  linarith

/-- Non-negativity of incremental dissipation `ΔQ = Q(H_new) - Q(H_old) ≥ 0`. -/
theorem delta_dissipation_nonneg (p : BilinearParams) {H_old H_new : ℝ} (h : H_old ≤ H_new) :
    0 ≤ p.dissipation H_new - p.dissipation H_old :=
  sub_nonneg.mpr (p.dissipation_mono h)

/-- Derivative of `freeEnergy` wrt `h` at fixed `D` is `traction`. -/
theorem hasDerivAt_freeEnergy_h (p : BilinearParams) (h D : ℝ) :
    HasDerivAt (fun x => p.freeEnergy x D) (p.traction h D) h := by
  unfold freeEnergy traction
  have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
    simpa using (hasDerivAt_pow 2 h)
  have hmul := hd.const_mul ((1 / 2 : ℝ) * (1 - D) * p.Kn)
  convert hmul using 1
  ring

/-- Negative derivative of `freeEnergy` wrt `D` at fixed `h` is `drivingForce`. -/
theorem hasDerivAt_freeEnergy_D (p : BilinearParams) (h D : ℝ) :
    HasDerivAt (fun d => p.freeEnergy h d) (-p.drivingForce h) D := by
  unfold freeEnergy drivingForce
  have hd : HasDerivAt (fun d : ℝ => 1 - d) (0 - 1) D :=
    (hasDerivAt_const D (1 : ℝ)).sub (hasDerivAt_id D)
  have hmul := (hd.const_mul (1 / 2 : ℝ)).mul_const (p.Kn * h ^ 2)
  have hfn : (fun d : ℝ => (1 / 2 : ℝ) * (1 - d) * (p.Kn * h ^ 2)) =
      (fun d : ℝ => (1 / 2 : ℝ) * (1 - d) * p.Kn * h ^ 2) := by
    ext d; ring
  rw [hfn] at hmul
  convert hmul using 1
  ring

/-- Exact derivative of damage on `(a, b)`: `D'(H) = a b / ((b - a) H²)` (eq. 0-4). -/
theorem hasDerivAt_damage (p : BilinearParams) {H : ℝ} (ha : p.a < H) (hb : H < p.b) :
    HasDerivAt p.damage (p.a * p.b / ((p.b - p.a) * H ^ 2)) H := by
  have hHpos : 0 < H := lt_trans p.a_pos ha
  have hH : H ≠ 0 := hHpos.ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  -- Rewrite D(x) = b/(b-a) - (a*b/(b-a)) * x⁻¹ on a neighborhood of H
  have hEq : p.damage =ᶠ[nhds H] fun x => p.b / (p.b - p.a) - (p.a * p.b / (p.b - p.a)) * x⁻¹ := by
    have hIoo : Set.Ioo p.a p.b ∈ nhds H := Ioo_mem_nhds ha hb
    filter_upwards [hIoo] with x hx
    rw [p.damage_of_mem_Ioo hx.1 hx.2]
    have hx0 : x ≠ 0 := (lt_trans p.a_pos hx.1).ne'
    field_simp [hx0, hba]
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(H ^ 2)⁻¹) H := hasDerivAt_inv hH
  have hlin : HasDerivAt (fun x : ℝ => p.b / (p.b - p.a) - (p.a * p.b / (p.b - p.a)) * x⁻¹)
      (0 - (p.a * p.b / (p.b - p.a)) * (-(H ^ 2)⁻¹)) H :=
    (hasDerivAt_const H _).sub (hinv.const_mul _)
  have hderiv : (0 - (p.a * p.b / (p.b - p.a)) * (-(H ^ 2)⁻¹)) =
      p.a * p.b / ((p.b - p.a) * H ^ 2) := by
    field_simp [hH, hba]
    ring
  rw [hderiv] at hlin
  exact hlin.congr_of_eventuallyEq hEq

/-- Exact derivative of cumulative dissipation on `(a, b)`: `Q'(H) = G_{Ic} / (b - a)`. -/
theorem hasDerivAt_dissipation (p : BilinearParams) {H : ℝ} (ha : p.a < H) (hb : H < p.b) :
    HasDerivAt p.dissipation (p.GIc / (p.b - p.a)) H := by
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  have hEq : p.dissipation =ᶠ[nhds H] fun x => p.GIc * (x - p.a) / (p.b - p.a) := by
    have hIoo : Set.Ioo p.a p.b ∈ nhds H := Ioo_mem_nhds ha hb
    filter_upwards [hIoo] with x hx
    exact p.dissipation_of_mem_Icc hx.1.le hx.2.le
  have hd : HasDerivAt (fun x : ℝ => p.GIc * (x - p.a) / (p.b - p.a))
      (p.GIc * (1 - 0) / (p.b - p.a)) H := by
    exact (((hasDerivAt_id H).sub (hasDerivAt_const H p.a)).const_mul p.GIc).div_const (p.b - p.a)
  have hsimp : p.GIc * (1 - 0) / (p.b - p.a) = p.GIc / (p.b - p.a) := by ring
  rw [hsimp] at hd
  exact hd.congr_of_eventuallyEq hEq

/-- **Thermodynamic Dissipation Rate Identity (eq. 0-5)**:
For `a < H < b`, `Y(H) · D'(H) = G_{Ic} / (b - a)`. -/
theorem drivingForce_mul_damageDeriv (p : BilinearParams) {H : ℝ} (ha : p.a < H) :
    p.drivingForce H * (p.a * p.b / ((p.b - p.a) * H ^ 2)) = p.GIc / (p.b - p.a) := by
  unfold drivingForce
  have hH : H ≠ 0 := (lt_trans p.a_pos ha).ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  have hKab := p.Kn_mul_a_mul_b
  field_simp [hH, hba]
  nlinarith [hKab]

/-- **Strict Discrepancy `G_{Ic} D(H) > Q(H)` on `(a, b)`** (eq. 0-6 / C3.2):
`G_{Ic} D(H) - Q(H) = G_{Ic} (H - a)(b - H) / (H (b - a)) > 0`. -/
theorem GIc_mul_damage_sub_dissipation (p : BilinearParams) {H : ℝ}
    (ha : p.a < H) (hb : H < p.b) :
    p.GIc * p.damage H - p.dissipation H =
      p.GIc * (H - p.a) * (p.b - H) / (H * (p.b - p.a)) := by
  rw [p.damage_of_mem_Ioo ha hb, p.dissipation_of_mem_Icc ha.le hb.le]
  have hH : H ≠ 0 := (lt_trans p.a_pos ha).ne'
  have hba : p.b - p.a ≠ 0 := p.b_sub_a_pos.ne'
  field_simp [hH, hba]

theorem GIc_mul_damage_gt_dissipation (p : BilinearParams) {H : ℝ}
    (ha : p.a < H) (hb : H < p.b) :
    p.dissipation H < p.GIc * p.damage H := by
  have hsub := p.GIc_mul_damage_sub_dissipation ha hb
  have hH : 0 < H := lt_trans p.a_pos ha
  have hpos : 0 < p.GIc * (H - p.a) * (p.b - H) / (H * (p.b - p.a)) :=
    div_pos (mul_pos (mul_pos p.GIc_pos (sub_pos.mpr ha)) (sub_pos.mpr hb))
      (mul_pos hH p.b_sub_a_pos)
  linarith

/-! ### Ideal Elastic-Brittle Fracture Reference (Route R, eq. 0-7) -/

/-- Critical brittle opening `h_c = √(2 G_{Ic} / K_n)`. -/
noncomputable def brittleOpening (p : BilinearParams) : ℝ :=
  Real.sqrt (2 * p.GIc / p.Kn)

/-- Critical brittle traction `t_c = K_n h_c`. -/
noncomputable def brittleTraction (p : BilinearParams) : ℝ :=
  p.Kn * p.brittleOpening

theorem brittle_energy_eq_GIc (p : BilinearParams) :
    (1 / 2 : ℝ) * p.Kn * (p.brittleOpening) ^ 2 = p.GIc := by
  unfold brittleOpening
  have hnn : 0 ≤ 2 * p.GIc / p.Kn :=
    div_nonneg (mul_nonneg (by norm_num) p.GIc_pos.le) p.Kn_pos.le
  rw [Real.sq_sqrt hnn]
  field_simp [p.Kn_pos.ne']

/-- Route R comparison: `a < h_c < b` and `t_c > N` whenever `b > a`. -/
theorem a_lt_brittleOpening_lt_b (p : BilinearParams) :
    p.a < p.brittleOpening ∧ p.brittleOpening < p.b := by
  unfold brittleOpening
  have hnn : 0 ≤ 2 * p.GIc / p.Kn :=
    div_nonneg (mul_nonneg (by norm_num) p.GIc_pos.le) p.Kn_pos.le
  have hKab := p.Kn_mul_a_mul_b
  have hprod : 2 * p.GIc / p.Kn = p.a * p.b := by
    field_simp [p.Kn_pos.ne']
    linarith
  rw [hprod]
  constructor
  · have h1 : p.a ^ 2 < p.a * p.b := by nlinarith [p.a_pos, p.a_lt_b]
    calc p.a = Real.sqrt (p.a ^ 2) := (Real.sqrt_sq p.a_pos.le).symm
      _ < Real.sqrt (p.a * p.b) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  · have h2 : p.a * p.b < p.b ^ 2 := by nlinarith [p.b_pos, p.a_lt_b]
    calc Real.sqrt (p.a * p.b) < Real.sqrt (p.b ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg p.a_pos.le p.b_pos.le) h2
      _ = p.b := Real.sqrt_sq p.b_pos.le

theorem N_lt_brittleTraction (p : BilinearParams) : p.N < p.brittleTraction := by
  unfold brittleTraction
  have ha := (p.a_lt_brittleOpening_lt_b).1
  calc p.N = p.Kn * p.a := p.Kn_mul_a.symm
    _ < p.Kn * p.brittleOpening := mul_lt_mul_of_pos_left ha p.Kn_pos

end BilinearParams

/-! ### Default Material Parameters (Section 3 & T0 Exact Checks) -/

/-- Default constructed test parameters: `K_n = 1000`, `N = 10`, `G_{Ic} = 0.5`. -/
noncomputable def defaultParams : BilinearParams where
  Kn := 1000
  N := 10
  GIc := 1 / 2
  Kn_pos := by norm_num
  N_pos := by norm_num
  GIc_pos := by norm_num
  softening := by norm_num

theorem defaultParams_a : defaultParams.a = 1 / 100 := by
  unfold BilinearParams.a defaultParams; norm_num

theorem defaultParams_b : defaultParams.b = 1 / 10 := by
  unfold BilinearParams.b defaultParams; norm_num

/-- T0 midpoint (`H = 0.055 = 11 / 200`): `D = 10/11`, `t = 5`, `ψ = 0.1375`, `Q = 0.25`. -/
theorem T0_midpoint_values :
    defaultParams.damage (11 / 200) = 10 / 11 ∧
    defaultParams.traction (11 / 200) (defaultParams.damage (11 / 200)) = 5 ∧
    defaultParams.freeEnergy (11 / 200) (defaultParams.damage (11 / 200)) = 11 / 80 ∧
    defaultParams.dissipation (11 / 200) = 1 / 4 := by
  have ha : defaultParams.a < (11 / 200 : ℝ) := by rw [defaultParams_a]; norm_num
  have hb : (11 / 200 : ℝ) < defaultParams.b := by rw [defaultParams_b]; norm_num
  have hD : defaultParams.damage (11 / 200) = 10 / 11 := by
    rw [defaultParams.damage_of_mem_Ioo ha hb, defaultParams_a, defaultParams_b]
    norm_num
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hD]
    unfold BilinearParams.traction defaultParams
    norm_num
  · rw [hD]
    unfold BilinearParams.freeEnergy defaultParams
    norm_num
  · rw [defaultParams.dissipation_of_mem_Icc ha.le hb.le, defaultParams_a, defaultParams_b]
    unfold defaultParams; norm_num

/-- Degenerate T0 check: when `G_{Ic} = 0.05`, `b = a = 0.01` and bilinear softening fails. -/
theorem T0_degenerate_GIc :
    (2 * (1 / 20 : ℝ) / 10) = (10 / 1000 : ℝ) ∧
    ¬ ((10 : ℝ) ^ 2 / (2 * 1000) < (1 / 20 : ℝ)) := by
  constructor <;> norm_num

end PDCZM
end PeriLean
