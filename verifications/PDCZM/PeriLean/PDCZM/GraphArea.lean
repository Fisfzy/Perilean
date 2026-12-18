import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import PeriLean.PDCZM.EvolutionTangent

/-!
# CUF-LW Interlayer PD-CZM: Graph Area, Macroscopic Energy, Identifiability & Counterexamples

Machine-checked formalization of Tasks A3, B3, C2, and C3 from the CUF-LW
interlayer PD-CZM theoretical derivation and verification report:

* **Task A3**: Cross-boundary half-weight area identity `W_live(I) = ∑_{i ∈ I} A_i - C(I)`
  (eq. A3-2), full-graph total weight conservation `W_live(univ) = ∑ A_i`, and precrack
  energy-deficit proof.
* **Task B3**: Macroscopic fracture energy under uniform opening (eq. B3-1), exact
  recovery of local CZM (Route L) when cross-bonds vanish, intact elastic equivalence at
  `β = 1`, and T6 two-node benchmark identities.
* **Task C2**: General intact linear nodal-force formula (eq. C2-1), total-force
  parameter non-identifiability `∑ p_i = K_n ∑ A_i g_i` (eq. C2-3), and T7 4-node
  closed-form analytic inversion of `(β, p_x, p_y)` (eq. C2-4–C2-6).
* **Task C3**: All five counterexamples C3.1–C3.5 refuting incorrect model simplifications
  and establishing the sub-threshold neighbor-induced unloading phenomenon (C3.5).
-/

namespace PeriLean
namespace PDCZM

open scoped BigOperators
open Finset

/-! ### Task A3: Normalized Bond Graph & Cross-Boundary Half-Weight Identity -/

/-- A normalized symmetric bond-weight graph on `n` interface nodes.
Entry `m i j` represents the half-weight assigned to ordered pair `(i, j)`:
self-bond weight is `w_{ii} = m i i`, and unordered cross-bond `(i, j)` (`i < j`)
has weight `w_{ij} = 2 * m i j`. Normalization `∑ j, m i j = A i` guarantees
every node owns total bond weight `A i`. -/
structure NormalizedGraph (n : ℕ) where
  A : Fin n → ℝ
  m : Fin n → Fin n → ℝ
  symm : ∀ i j, m i j = m j i
  nonneg : ∀ i j, 0 ≤ m i j
  row_sum : ∀ i, ∑ j : Fin n, m i j = A i

/-- Live bond weight of an intact node subset `I ⊆ Fin n`:
`W_live(I) = ∑_{i ∈ I} ∑_{j ∈ I} m_{ij}` (equals `∑_{i ∈ I} w_{ii} + ∑_{i<j ∈ I} w_{ij}`). -/
def NormalizedGraph.liveWeight {n : ℕ} (G : NormalizedGraph n) (I : Finset (Fin n)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, G.m i j

/-- Cross-boundary half-weight cut `C(I) = ∑_{i ∈ I} ∑_{j ∈ Iᶜ} m_{ij}` between intact
nodes `I` and precracked/complement nodes `Iᶜ`. -/
def NormalizedGraph.cutWeight {n : ℕ} (G : NormalizedGraph n) (I : Finset (Fin n)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ Iᶜ, G.m i j

/-- **Undirected Bond Weight Decomposition**:
For any subset `I`, `∑_{i ∈ I} ∑_{j ∈ I} m_{ij}` equals the sum of self-bond weights
`m_{ii}` plus unordered cross-bond weights `2 m_{ij}` (`i < j`). -/
theorem NormalizedGraph.liveWeight_eq_self_add_cross {n : ℕ} (G : NormalizedGraph n)
    (I : Finset (Fin n)) :
    G.liveWeight I =
      (∑ i ∈ I, G.m i i) +
      ∑ i ∈ I, ∑ j ∈ I, if i < j then 2 * G.m i j else 0 := by
  unfold NormalizedGraph.liveWeight
  have hsplit : ∀ i ∈ I, ∑ j ∈ I, G.m i j =
      G.m i i + (∑ j ∈ I, if i < j then G.m i j else 0) +
      (∑ j ∈ I, if j < i then G.m i j else 0) := by
    intro i hi
    have hdiag : G.m i i = ∑ j ∈ I, if i = j then G.m i j else 0 := by
      simp [hi]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · subst heq; simp
    · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
  have hsum := Finset.sum_congr rfl hsplit
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : (∑ i ∈ I, ∑ j ∈ I, if j < i then G.m i j else 0) =
      ∑ i ∈ I, ∑ j ∈ I, if i < j then G.m i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm j i]
  rw [hswap, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **Cross-Boundary Half-Weight Identity (eq. A3-2)**:
For any intact node set `I`, deleting all bonds touching the complement `Iᶜ` without
renormalizing yields live bond weight `W_live(I) = (∑_{i ∈ I} A_i) - C(I)`. -/
theorem NormalizedGraph.liveWeight_eq_area_sub_cut {n : ℕ} (G : NormalizedGraph n)
    (I : Finset (Fin n)) :
    G.liveWeight I = (∑ i ∈ I, G.A i) - G.cutWeight I := by
  unfold NormalizedGraph.liveWeight NormalizedGraph.cutWeight
  have hrow : ∀ i ∈ I, (∑ j ∈ I, G.m i j) + (∑ j ∈ Iᶜ, G.m i j) = G.A i := by
    intro i _
    rw [Finset.sum_add_sum_compl, G.row_sum i]
  have htot : (∑ i ∈ I, ∑ j ∈ I, G.m i j) + (∑ i ∈ I, ∑ j ∈ Iᶜ, G.m i j) = ∑ i ∈ I, G.A i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hrow
  linarith

/-- **Full-Graph Total Weight Conservation**:
On the complete interface `I = univ`, the cut weight vanishes and `W_live(univ) = ∑_i A_i`. -/
theorem NormalizedGraph.liveWeight_univ {n : ℕ} (G : NormalizedGraph n) :
    G.liveWeight Finset.univ = ∑ i : Fin n, G.A i := by
  rw [G.liveWeight_eq_area_sub_cut]
  unfold NormalizedGraph.cutWeight
  simp

/-- **Strict Precrack Area Deficit**:
If at least one strictly positive cross-bond connects `I` to `Iᶜ`, then naive bond
deletion without renormalization leaves `W_live(I) < ∑_{i ∈ I} A_i`, causing a strict
fracture-energy deficit `G_Ic * W_live(I) < G_Ic * ∑_{i ∈ I} A_i`. -/
theorem NormalizedGraph.precrack_energy_deficit {n : ℕ} (G : NormalizedGraph n)
    (I : Finset (Fin n)) (p : BilinearParams)
    {i₀ j₀ : Fin n} (hi₀ : i₀ ∈ I) (hj₀ : j₀ ∈ Iᶜ) (hpos : 0 < G.m i₀ j₀) :
    G.liveWeight I < ∑ i ∈ I, G.A i ∧
    p.GIc * G.liveWeight I < p.GIc * (∑ i ∈ I, G.A i) := by
  have hcut_pos : 0 < G.cutWeight I := by
    unfold NormalizedGraph.cutWeight
    have hinner : G.m i₀ j₀ ≤ ∑ j ∈ Iᶜ, G.m i₀ j :=
      Finset.single_le_sum (fun j _ => G.nonneg i₀ j) hj₀
    have houter : (∑ j ∈ Iᶜ, G.m i₀ j) ≤ ∑ i ∈ I, ∑ j ∈ Iᶜ, G.m i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => G.nonneg i j) hi₀
    linarith
  have hlt : G.liveWeight I < ∑ i ∈ I, G.A i := by
    rw [G.liveWeight_eq_area_sub_cut]
    linarith
  exact ⟨hlt, mul_lt_mul_of_pos_left hlt p.GIc_pos⟩

/-! ### Task B3: Macroscopic Fracture Energy, Uniform Normalization & Local Limit -/

/-- Total strain energy on a normalized graph under nodal opening field `g` and
bond-wise damage `D : Fin n → Fin n → ℝ`:
`E_Γ = ∑_i ∑_j m_{ij} ψ(h_{ij}, D_{ij})`. -/
noncomputable def NormalizedGraph.totalFreeEnergy {n : ℕ} (G : NormalizedGraph n)
    (p : BilinearParams) (β : ℝ) (g : Fin n → ℝ) (D : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, G.m i j * p.freeEnergy (bondOpening β (g i) (g j)) (D i j)

/-- Total cumulative dissipation on a normalized graph under bond-wise history `H`:
`D_Γ = ∑_i ∑_j m_{ij} Q(H_{ij})`. -/
noncomputable def NormalizedGraph.totalDissipation {n : ℕ} (G : NormalizedGraph n)
    (p : BilinearParams) (H : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, G.m i j * p.dissipation (H i j)

/-- **Uniform-Opening Normalization Theorem (eq. B3-1)**:
Under uniform opening `g_i = g ≥ 0` on any normalized graph `G`:
1. Total strain energy equals `(∑ A_i) * ψ(g, D(g))`, independent of `β` and horizon;
2. Total dissipation equals `(∑ A_i) * Q(g)`, independent of `β` and horizon;
3. For complete separation `g ≥ b`, total dissipation equals `G_Ic * ∑ A_i`. -/
theorem NormalizedGraph.uniform_opening_exact {n : ℕ} (G : NormalizedGraph n)
    (p : BilinearParams) (β : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    G.totalFreeEnergy p β (fun _ => g) (fun _ _ => p.damage g) =
      (∑ i : Fin n, G.A i) * p.freeEnergy g (p.damage g) ∧
    G.totalDissipation p (fun _ _ => g) =
      (∑ i : Fin n, G.A i) * p.dissipation g ∧
    (p.b ≤ g → G.totalDissipation p (fun _ _ => g) = p.GIc * ∑ i : Fin n, G.A i) := by
  have hE : G.totalFreeEnergy p β (fun _ => g) (fun _ _ => p.damage g) =
      (∑ i : Fin n, G.A i) * p.freeEnergy g (p.damage g) := by
    unfold NormalizedGraph.totalFreeEnergy
    simp only [bondOpening_uniform g hg, ← Finset.sum_mul, G.row_sum]
  have hQ : G.totalDissipation p (fun _ _ => g) =
      (∑ i : Fin n, G.A i) * p.dissipation g := by
    unfold NormalizedGraph.totalDissipation
    simp only [← Finset.sum_mul, G.row_sum]
  refine ⟨hE, hQ, ?_⟩
  intro hgb
  rw [hQ, p.dissipation_of_ge_b hgb]
  ring

/-- **Local-Limit Recovery (Self-Bonds Only → Route L)**:
If a normalized graph has no cross-bonds (`m i j = 0` for `i ≠ j`), then `m i i = A i`
and for any arbitrary non-uniform field `g ≥ 0` and nodal damage `D_i`, the nonlocal
total strain energy and dissipation coincide identically with local CZM Route L. -/
theorem NormalizedGraph.selfBondOnly_recovers_local {n : ℕ} (G : NormalizedGraph n)
    (p : BilinearParams) (β : ℝ)
    (hlocal : ∀ i j, i ≠ j → G.m i j = 0)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (D : Fin n → ℝ) :
    (∀ i, G.m i i = G.A i) ∧
    G.totalFreeEnergy p β g (fun i _ => D i) =
      ∑ i : Fin n, G.A i * p.freeEnergy (g i) (D i) ∧
    G.totalDissipation p (fun i _ => g i) =
      ∑ i : Fin n, G.A i * p.dissipation (g i) := by
  have hdiag : ∀ i, G.m i i = G.A i := by
    intro i
    rw [← G.row_sum i]
    symm
    rw [Finset.sum_eq_single i]
    · intro j _ hji; exact hlocal i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨hdiag, ?_, ?_⟩
  · unfold NormalizedGraph.totalFreeEnergy
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag i, bondOpening_uniform (g i) (hg i)]
    · intro j _ hji; rw [hlocal i j hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · unfold NormalizedGraph.totalDissipation
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag i]
    · intro j _ hji; rw [hlocal i j hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Intact Elastic Equivalence at `β = 1` (Task B3.3)**:
When `β = 1` and all bonds are intact (`D = 0`), `h_{ij}² = (g_i² + g_j²) / 2`, so the
nonlocal total elastic strain energy equals the local CZM elastic energy
`∑_i (1/2) A_i K_n g_i²` identically for ANY non-uniform field `g` and ANY normalized
graph `G` (even with cross-bonds). -/
theorem NormalizedGraph.intact_elastic_beta_one_eq_local {n : ℕ} (G : NormalizedGraph n)
    (p : BilinearParams) (g : Fin n → ℝ) :
    G.totalFreeEnergy p 1 g (fun _ _ => 0) =
      ∑ i : Fin n, G.A i * p.freeEnergy (g i) 0 := by
  unfold NormalizedGraph.totalFreeEnergy BilinearParams.freeEnergy
  have hsq : ∀ i j, (bondOpening 1 (g i) (g j)) ^ 2 = (g i ^ 2 + g j ^ 2) / 2 := by
    intro i j
    rw [bondOpening_sq (by norm_num : (0 : ℝ) < 1)]
    unfold bondOpeningSq
    ring
  simp only [hsq]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n,
      G.m i j * (1 / 2 * (1 - 0) * p.Kn * ((g i ^ 2 + g j ^ 2) / 2))) =
      (1 / 4 * p.Kn) * (∑ i : Fin n, ∑ j : Fin n, G.m i j * g i ^ 2) +
      (1 / 4 * p.Kn) * (∑ i : Fin n, ∑ j : Fin n, G.m i j * g j ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, G.m i j * g i ^ 2) = ∑ i : Fin n, G.A i * g i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, G.row_sum i]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, G.m i j * g j ^ 2) = ∑ i : Fin n, G.A i * g i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : ∑ i : Fin n, G.m i j = G.A j := by
      simp_rw [G.symm _ j]; exact G.row_sum j
    rw [← Finset.sum_mul, hcol]
  rw [h1, h2, ← add_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Task C2: Intact Linear Response, Total-Force Non-Identifiability & T7 Inversion -/

/-- Intact elastic nodal cohesive force at node `i` on a normalized graph `G` (eq. C2-1):
`p_i = K_n * [m_{ii} g_i + ∑_{j ≠ i} 2 m_{ij} ((1 + β)/4 g_i + (1 - β)/4 g_j)]`. -/
noncomputable def NormalizedGraph.intactNodalForce {n : ℕ} (G : NormalizedGraph n)
    (Kn β : ℝ) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  Kn * ∑ j : Fin n, G.m i j * (((1 + β) / 2) * g i + ((1 - β) / 2) * g j)

/-- **Intact Nodal Force Decomposition (eq. C2-1)**:
`p_i = A_i K_n g_i + K_n ((1 - β) / 2) (∑_j m_{ij} g_j - A_i g_i)`. -/
theorem NormalizedGraph.intactNodalForce_eq {n : ℕ} (G : NormalizedGraph n)
    (Kn β : ℝ) (g : Fin n → ℝ) (i : Fin n) :
    G.intactNodalForce Kn β g i =
      G.A i * Kn * g i +
      Kn * ((1 - β) / 2) * ((∑ j : Fin n, G.m i j * g j) - G.A i * g i) := by
  unfold NormalizedGraph.intactNodalForce
  have hsum : (∑ j : Fin n, G.m i j * (((1 + β) / 2) * g i + ((1 - β) / 2) * g j)) =
      ((1 + β) / 2) * g i * (∑ j : Fin n, G.m i j) +
      ((1 - β) / 2) * (∑ j : Fin n, G.m i j * g j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, G.row_sum i]
  ring

/-- **Total-Force Parameter Non-Identifiability Theorem (eq. C2-3)**:
For ANY normalized symmetric graph `G`, ANY `β`, and ANY intact opening vector `g`,
the total cohesive force `∑_i p_i` equals `K_n ∑_i A_i g_i` — strictly independent of
`β` and of the nonlocal weight matrix `m` (horizon `δ_x, δ_y`). Hence total-force
measurements alone CANNOT identify any nonlocal parameter. -/
theorem NormalizedGraph.totalIntactForce_independent_of_nonlocal {n : ℕ} (G : NormalizedGraph n)
    (Kn β : ℝ) (g : Fin n → ℝ) :
    ∑ i : Fin n, G.intactNodalForce Kn β g i = Kn * ∑ i : Fin n, G.A i * g i := by
  simp_rw [G.intactNodalForce_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero : (∑ i : Fin n, ((∑ j : Fin n, G.m i j * g j) - G.A i * g i)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, G.m i j * g j) = ∑ j : Fin n, G.A j * g j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcol : ∑ i : Fin n, G.m i j = G.A j := by
        simp_rw [G.symm _ j]; exact G.row_sum j
      rw [← Finset.sum_mul, hcol]
    rw [hswap, sub_self]
  rw [hzero, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **T7 4-Node Closed-Form Coupling & Analytic Inversion (eq. C2-4–C2-6)**:
On the 4-node square patch with directional coupling ratios `p_x, p_y ∈ (0, 1)` and
`β < 1`, the three non-uniform step/diagonal observables
`α_x = ((1 - β)/2) p_x`, `α_y = ((1 - β)/2) p_y`,
`α_xy = ((1 - β)/2) (p_x (1 - p_y) + (1 - p_x) p_y)`
satisfy:
1. `α_xy = α_x + α_y - (4 / (1 - β)) α_x α_y` (eq. C2-5);
2. `0 < α_x + α_y - α_xy`;
3. Exact closed-form recovery (eq. C2-6):
   `4 α_x α_y / (α_x + α_y - α_xy) = 1 - β`,
   `2 α_x / (1 - β) = p_x`, `2 α_y / (1 - β) = p_y`. -/
theorem C2_T7_analytic_inversion {β px py : ℝ} (hβ : β < 1) (hpx : 0 < px) (hpy : 0 < py) :
    let αx := ((1 - β) / 2) * px
    let αy := ((1 - β) / 2) * py
    let αxy := ((1 - β) / 2) * (px * (1 - py) + (1 - px) * py)
    αxy = αx + αy - (4 / (1 - β)) * αx * αy ∧
    0 < αx + αy - αxy ∧
    4 * αx * αy / (αx + αy - αxy) = 1 - β ∧
    2 * αx / (1 - β) = px ∧
    2 * αy / (1 - β) = py := by
  intro αx αy αxy
  have h1mβ : 0 < 1 - β := by linarith
  have h1mβ_ne : 1 - β ≠ 0 := h1mβ.ne'
  have hdiff : αx + αy - αxy = (1 - β) * px * py := by
    dsimp only [αx, αy, αxy]; ring
  have hdiff_pos : 0 < αx + αy - αxy := by
    rw [hdiff]; positivity
  refine ⟨?_, hdiff_pos, ?_, ?_, ?_⟩
  · dsimp only [αx, αy, αxy]
    field_simp [h1mβ_ne]
    ring
  · rw [hdiff]
    dsimp only [αx, αy]
    have hpx_ne : px ≠ 0 := hpx.ne'
    have hpy_ne : py ≠ 0 := hpy.ne'
    field_simp [h1mβ_ne, hpx_ne, hpy_ne]
    ring
  · dsimp only [αx]; field_simp [h1mβ_ne]
  · dsimp only [αy]; field_simp [h1mβ_ne]

/-! ### Task C3: Five Counterexamples (C3.1–C3.5) -/

/-- **Counterexample C3.1**: Replacing history peak `H` by current opening `h` (`D = D(h)`)
causes damage to decrease upon unloading from `0.055` back to `0` (`D(0) = 0 < 10/11 = D(0.055)`),
violating damage irreversibility `D(H_new) ≥ D(H_old)`. -/
theorem C3_1_current_opening_violates_irreversibility :
    defaultParams.damage 0 < defaultParams.damage (11 / 200) ∧
    defaultParams.damage 0 = 0 ∧
    defaultParams.damage (11 / 200) = 10 / 11 := by
  have h0 : defaultParams.damage 0 = 0 :=
    defaultParams.damage_of_le_a (by rw [defaultParams_a]; norm_num)
  have hmid : defaultParams.damage (11 / 200) = 10 / 11 := T0_midpoint_values.1
  exact ⟨by rw [h0, hmid]; norm_num, h0, hmid⟩

/-- **Counterexample C3.2**: Replacing cumulative dissipation `Q(H)` by `G_Ic * D(H)`
overcounts dissipation at `H = 0.055`: `G_Ic * D(0.055) = 5/11 ≠ 1/4 = Q(0.055)`
(exact discrepancy `+9/44 > 0`). -/
theorem C3_2_GIc_mul_damage_ne_dissipation :
    defaultParams.GIc * defaultParams.damage (11 / 200) = 5 / 11 ∧
    defaultParams.dissipation (11 / 200) = 1 / 4 ∧
    defaultParams.GIc * defaultParams.damage (11 / 200) -
      defaultParams.dissipation (11 / 200) = 9 / 44 ∧
    defaultParams.GIc * defaultParams.damage (11 / 200) ≠
      defaultParams.dissipation (11 / 200) := by
  have hD : defaultParams.damage (11 / 200) = 10 / 11 := T0_midpoint_values.1
  have hQ : defaultParams.dissipation (11 / 200) = 1 / 4 := T0_midpoint_values.2.2.2
  have hGIc : defaultParams.GIc = 1 / 2 := rfl
  refine ⟨?_, hQ, ?_, ?_⟩
  · rw [hGIc, hD]; norm_num
  · rw [hGIc, hD, hQ]; norm_num
  · rw [hGIc, hD, hQ]; norm_num

/-- **Counterexample C3.3**: Setting `β = 1` alone does NOT equate Route B to local Route L
under non-uniform softening: at `g_i = 1.2 a = 3/250, g_j = 0`, the cross-bond opening
`h_ij(β = 1) = (3/250)/√2 < a` remains elastic (`D_ij = 0`) while the self-bond softens
(`D_ii = 5/27 > 0`), so `D_ij ≠ D_ii`. -/
theorem C3_3_beta_one_ne_local_in_softening :
    let g_i : ℝ := 3 / 250
    let h_ij := bondOpening 1 g_i 0
    h_ij < defaultParams.a ∧
    defaultParams.a < g_i ∧
    defaultParams.damage h_ij = 0 ∧
    defaultParams.damage g_i = 5 / 27 ∧
    defaultParams.damage h_ij ≠ defaultParams.damage g_i := by
  intro g_i h_ij
  have hh_lt : h_ij < defaultParams.a := by
    show Real.sqrt (bondOpeningSq 1 g_i 0) < defaultParams.a
    have hsq : bondOpeningSq 1 g_i 0 < defaultParams.a ^ 2 := by
      unfold bondOpeningSq; rw [defaultParams_a]; norm_num
    calc Real.sqrt (bondOpeningSq 1 g_i 0)
        < Real.sqrt (defaultParams.a ^ 2) :=
          Real.sqrt_lt_sqrt (bondOpeningSq_nonneg (by norm_num) g_i 0) hsq
      _ = defaultParams.a := Real.sqrt_sq defaultParams.a_pos.le
  have hgi_gt : defaultParams.a < g_i := by rw [defaultParams_a]; norm_num
  have hgi_lt : g_i < defaultParams.b := by rw [defaultParams_b]; norm_num
  have hDij : defaultParams.damage h_ij = 0 := defaultParams.damage_of_le_a hh_lt.le
  have hDii : defaultParams.damage g_i = 5 / 27 := by
    rw [defaultParams.damage_of_mem_Ioo hgi_gt hgi_lt, defaultParams_a, defaultParams_b]
    norm_num
  exact ⟨hh_lt, hgi_gt, hDij, hDii, by rw [hDij, hDii]; norm_num⟩

/-- **Counterexample C3.4**: Charging an additional geometric fracture energy `G_Ic * A_0`
after continuous softening to `g = b` has already dissipated `G_Ic * A_0` double-counts
fracture energy (`2 G_Ic A_0 ≠ G_Ic A_0`), producing a negative energy residual `-G_Ic A_0 < 0`. -/
theorem C3_4_double_charging_fracture_energy (p : BilinearParams) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    let Q_soft := A₀ * p.dissipation p.b
    let Q_double := Q_soft + p.GIc * A₀
    Q_soft = p.GIc * A₀ ∧
    Q_double = 2 * p.GIc * A₀ ∧
    Q_soft - Q_double = -(p.GIc * A₀) ∧
    Q_soft - Q_double < 0 := by
  intro Q_soft Q_double
  have hQs : Q_soft = p.GIc * A₀ := by
    show A₀ * p.dissipation p.b = p.GIc * A₀
    rw [p.dissipation_of_ge_b le_rfl]; ring
  have hQd : Q_double = 2 * p.GIc * A₀ := by
    show Q_soft + p.GIc * A₀ = 2 * p.GIc * A₀
    rw [hQs]; ring
  have hres : Q_soft - Q_double = -(p.GIc * A₀) := by rw [hQs, hQd]; ring
  have hneg : Q_soft - Q_double < 0 := by
    rw [hres]; nlinarith [p.GIc_pos]
  exact ⟨hQs, hQd, hres, hneg⟩

/-- **Counterexample C3.5 (Sub-Threshold Neighbor-Induced Unloading)**:
With T1 weights (`w_ii = 1/2, w_ij = 1, β = 1/2`) and default parameters, hold node `i`
fixed strictly below initiation at `g_i = 0.008 < a = 0.01`:
* at `g_j = 0`: `p_i = 7` N (elastic);
* at `g_j = 0.008`: `p_i = 8` N (uniform elastic);
* at `g_j = 0.2`: `h_ij > b`, so cross-bond breaks (`D_ij = 1`) and `p_i = 4` N (`4 < 7`),
  a `3/7` (42.9%) drop below its initial elastic force despite `g_i < a` throughout. -/
theorem C3_5_subthreshold_neighbor_unloading :
    let g_i : ℝ := 8 / 1000
    let p_0 := twoPointForceI defaultParams (1 / 2) (1 / 2) 1 0 0 g_i 0
    let p_u := twoPointForceI defaultParams (1 / 2) (1 / 2) 1 0 0 g_i g_i
    let h_far := bondOpening (1 / 2) g_i (1 / 5)
    let D_far := defaultParams.damage h_far
    let p_far := twoPointForceI defaultParams (1 / 2) (1 / 2) 1 0 D_far g_i (1 / 5)
    g_i < defaultParams.a ∧
    p_0 = 7 ∧
    p_u = 8 ∧
    defaultParams.b < h_far ∧
    D_far = 1 ∧
    p_far = 4 ∧
    p_far < p_0 := by
  intro g_i p_0 p_u h_far D_far p_far
  have hgi_lt : g_i < defaultParams.a := by rw [defaultParams_a]; norm_num
  have hp0 : p_0 = 7 := by
    unfold p_0 twoPointForceI defaultParams; norm_num
  have hpu : p_u = 8 := by
    unfold p_u twoPointForceI defaultParams; norm_num
  have hfar_gt : defaultParams.b < h_far := by
    show defaultParams.b < Real.sqrt (bondOpeningSq (1 / 2) g_i (1 / 5))
    have hsq : defaultParams.b ^ 2 < bondOpeningSq (1 / 2) g_i (1 / 5) := by
      unfold bondOpeningSq; rw [defaultParams_b]; norm_num
    calc defaultParams.b
        = Real.sqrt (defaultParams.b ^ 2) := (Real.sqrt_sq defaultParams.b_pos.le).symm
      _ < Real.sqrt (bondOpeningSq (1 / 2) g_i (1 / 5)) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hDfar : D_far = 1 := defaultParams.damage_of_ge_b hfar_gt.le
  have hpfar : p_far = 4 := by
    show twoPointForceI defaultParams (1 / 2) (1 / 2) 1 0 D_far g_i (1 / 5) = 4
    rw [hDfar]
    unfold twoPointForceI defaultParams; norm_num
  exact ⟨hgi_lt, hp0, hpu, hfar_gt, hDfar, hpfar, by rw [hpfar, hp0]; norm_num⟩

end PDCZM
end PeriLean
