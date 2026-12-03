import PeriLean.FFTPDDO.FFT
import PeriLean.FFTPDDO.Stability
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# NUFFT Error Bound for Non-Uniform FFT-PDDO (非均匀粒子 NUFFT-PDDO 误差界)

When material points `x_j` do not coincide with the background grid `G`, FFT-PDDO is
evaluated by a non-uniform FFT (NUFFT) pipeline:
1. **Spreading**: particle data `V_j f_j` are spread to grid nodes with weights `S_j(y)`,
   `ρ(y) = ∑_j S_j(y) V_j f_j`.
2. **Grid correlation**: `(K ⋆ ρ)(z) = ∑_y K(y - z) ρ(y)`, computed exactly by FFT on `ZMod n`
   (`nufftCorr_fft_eq`).
3. **Interpolation**: back to particle `i` with weights `T_i(z)`.

This module proves:
- The NUFFT pipeline is a direct sum with an *effective kernel*
  `K̃(i, j) = ∑_z ∑_y T_i(z) K(y - z) S_j(y)` (`nufftCorr_eq_effectiveKernel`).
- **Residual identity**: for any approximate coefficient vector `c̃`,
  `D^b f(x_i) - bᵀ c̃ = a_iᵀ (m_i - A_i c̃)` with `a_i = A_i⁻¹ b`
  (`pddoOperator_sub_dotProduct_eq_residual`); for `Ã c̃ = m̃` the residual is
  `(m_i - m̃) + (Ã - A_i) c̃` (`perturbed_pddo_error_identity`).
- **Perturbation bound**: entrywise errors `εm` in `m_i` and `εA` in `A_i` yield
  `|D^b f(x_i) - bᵀ Ã⁻¹ m̃| ≤ ‖a_i‖₁ (εm + εA ‖c̃‖₁)` (`perturbed_pddo_error_bound`).
- **Kernel-level bounds**: an effective-kernel error `εK` gives
  `|m_i(q) - m̃_i(q)| ≤ εK ∑_j V_j |f_j|` and `|A_i(q,r) - Ã_i(q,r)| ≤ εK ∑_j V_j`.
- **Interpolation bound**: for nonnegative partition-of-unity spreading / interpolation
  weights with support radii `hS`, `hT` and an `L`-Lipschitz kernel profile,
  `|κ(x_j - x_i) - K̃(i, j)| ≤ L (hS + hT)` (`effectiveKernel_lipschitz_error`).
- **NUFFT-PDDO error bound** (`nufft_pddo_error_bound`):
  `|D^b f(x_i) - D̃^b f(x_i)| ≤ ‖a_i‖₁ (hS + hT) (Lm ∑_j V_j |f_j| + LA (∑_j V_j) ‖c̃‖₁)`,
  i.e. first order in the transfer radius, and zero error when particles sit on grid
  nodes (`nufft_pddo_exact_of_zero_radius`).
- **Second-order error bound** (`effectiveKernel_quadratic_error`,
  `nufft_pddo_quadratic_error_bound`): when spreading and interpolation also reproduce linear
  functions (`∑_y S_j(y) g_y = x_j`, `∑_z T_i(z) g_z = x_i`) and the kernel profiles satisfy a
  quadratic Taylor bound, the error improves to `O((hS + hT)²)`.
- **Coercivity preservation** (`nufft_shapeMatrix_coercive`,
  `nufft_shapeMatrix_coercive_of_lipschitz`): if `A_i` is `λ_min`-coercive, then `Ã_i` stays
  coercive with lower bound `λ_min - m · LA (hS + hT) ∑_j V_j`.

All bounds are in exact real arithmetic; floating-point FFT round-off is not modelled.
-/

/-! ### NUFFT transfer operators and effective kernel -/

/-- Spreading weights `S_j(y)` (particle `j` → grid node `y`) and interpolation weights
`T_i(z)` (grid node `z` → particle `i`) of a NUFFT transfer between particles `ι` and grid `G`. -/
structure NUFFTTransfer (ι G : Type*) where
  spread : ι → G → ℝ
  interp : ι → G → ℝ

/-- Spread particle data `V_j f_j` onto the grid: `ρ(y) = ∑_j S_j(y) V_j f_j`. -/
def spreadField {ι G : Type*} [Fintype ι] (tr : NUFFTTransfer ι G)
    (vol f : ι → ℝ) : G → ℝ :=
  fun y => ∑ j : ι, tr.spread j y * (vol j * f j)

/-- NUFFT evaluation at particle `i`: grid correlation `K ⋆ ρ` interpolated back to `i`,
`∑_z T_i(z) ∑_y K(y - z) ρ(y)`. -/
def nufftCorr {ι G : Type*} [Fintype G] [AddCommGroup G] (tr : NUFFTTransfer ι G)
    (K ρ : G → ℝ) (i : ι) : ℝ :=
  ∑ z : G, tr.interp i z * discreteCorr K ρ z

/-- Effective particle–particle kernel of the NUFFT pipeline:
`K̃(i, j) = ∑_z ∑_y T_i(z) K(y - z) S_j(y)`. -/
def effectiveKernel {ι G : Type*} [Fintype G] [AddCommGroup G] (tr : NUFFTTransfer ι G)
    (K : G → ℝ) (i j : ι) : ℝ :=
  ∑ z : G, ∑ y : G, tr.interp i z * K (y - z) * tr.spread j y

/-- **NUFFT = direct sum with the effective kernel**:
`∑_z T_i(z) (K ⋆ ρ)(z) = ∑_j K̃(i, j) V_j f_j`. -/
theorem nufftCorr_eq_effectiveKernel {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G]
    (tr : NUFFTTransfer ι G) (K : G → ℝ) (vol f : ι → ℝ) (i : ι) :
    nufftCorr tr K (spreadField tr vol f) i =
      ∑ j : ι, effectiveKernel tr K i j * (vol j * f j) := by
  unfold nufftCorr discreteCorr spreadField effectiveKernel
  calc
    ∑ z : G, tr.interp i z * ∑ y : G, K (y - z) * ∑ j : ι, tr.spread j y * (vol j * f j)
        = ∑ z : G, ∑ y : G, ∑ j : ι,
            tr.interp i z * K (y - z) * tr.spread j y * (vol j * f j) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ∑ z : G, ∑ j : ι, ∑ y : G,
            tr.interp i z * K (y - z) * tr.spread j y * (vol j * f j) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ j : ι, ∑ z : G, ∑ y : G,
            tr.interp i z * K (y - z) * tr.spread j y * (vol j * f j) :=
          Finset.sum_comm
    _ = ∑ j : ι, (∑ z : G, ∑ y : G, tr.interp i z * K (y - z) * tr.spread j y) *
            (vol j * f j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]

/-- **Exact FFT evaluation of the grid stage** on `ZMod n`:
`∑_z T_i(z) (K ⋆ ρ)(z) = ∑_z T_i(z) ℱ⁻¹(conj(ℱK) · ℱρ)(z)`. -/
theorem nufftCorr_fft_eq {ι : Type*} {n : ℕ} [NeZero n]
    (tr : NUFFTTransfer ι (ZMod n)) (K ρ : ZMod n → ℝ) (i : ι) :
    (nufftCorr tr K ρ i : ℂ) =
      ∑ z : ZMod n, (tr.interp i z : ℂ) *
        idft n (fun k => star (dft n (fun ξ => (K ξ : ℂ)) k) *
          dft n (fun y => (ρ y : ℂ)) k) z := by
  unfold nufftCorr
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [discreteCorr_eq_conv_reflect, ofReal_discreteConv, convC_eq_idft_mul]
  congr 2
  funext k
  rw [dft_reflect_real]

/-- NUFFT moment vector `m̃_i(q) = ∑_z T_i(z) (K_q ⋆ ρ_f)(z)` with `ρ_f = spread(V f)`. -/
def nufftMomentVector {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G] {m : ℕ}
    (tr : NUFFTTransfer ι G) (Km : Fin m → G → ℝ) (vol f : ι → ℝ) (i : ι) : Fin m → ℝ :=
  fun q => nufftCorr tr (Km q) (spreadField tr vol f) i

/-- NUFFT shape matrix `Ã_i(q, r) = ∑_z T_i(z) (K_{q,r} ⋆ ρ_1)(z)` with `ρ_1 = spread(V)`. -/
def nufftShapeMatrix {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G] {m : ℕ}
    (tr : NUFFTTransfer ι G) (KA : Fin m → Fin m → G → ℝ) (vol : ι → ℝ) (i : ι) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun q r => nufftCorr tr (KA q r) (spreadField tr vol fun _ => 1) i

/-! ### Residual identity and perturbation bound -/

/-- **Residual identity**: for any vector `c`,
`D^b f(x_i) - bᵀ c = a_iᵀ (m_i - A_i c)` with `a_i = A_i⁻¹ b`. -/
theorem pddoOperator_sub_dotProduct_eq_residual
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ) (c : Fin m → ℝ) :
    pddoOperator sys i cert b f - dotProduct b c =
      dotProduct (pddoCoeffs sys i cert b)
        (momentVector sys f i - (shapeMatrix sys i).mulVec c) := by
  have hD : pddoOperator sys i cert b f =
      dotProduct (pddoCoeffs sys i cert b) (momentVector sys f i) := by
    rw [pddoOperator_eq_moment_form, Matrix.dotProduct_mulVec]
    unfold pddoCoeffs
    rw [← Matrix.mulVec_transpose, cert.invMatrix_symmetric]
  have hAc : dotProduct (pddoCoeffs sys i cert b) ((shapeMatrix sys i).mulVec c) =
      dotProduct b c := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, shapeMatrix_symmetric,
      shapeMatrix_mulVec_pddoCoeffs]
  rw [dotProduct_sub, hD, hAc]

/-- **Perturbed PDDO error identity**: if `Ã c̃ = m̃` (any approximate shape matrix `Ã` and
moment vector `m̃`), then `D^b f(x_i) - bᵀ c̃ = a_iᵀ ((m_i - m̃) + (Ã - A_i) c̃)`. -/
theorem perturbed_pddo_error_identity
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ)
    (Atil : Matrix (Fin m) (Fin m) ℝ) (mtil ctil : Fin m → ℝ)
    (hc : Atil.mulVec ctil = mtil) :
    pddoOperator sys i cert b f - dotProduct b ctil =
      dotProduct (pddoCoeffs sys i cert b)
        ((momentVector sys f i - mtil) + (Atil - shapeMatrix sys i).mulVec ctil) := by
  rw [pddoOperator_sub_dotProduct_eq_residual, Matrix.sub_mulVec, hc]
  congr 1
  abel

/-- Discrete `ℓ¹` norm `‖v‖₁ = ∑_q |v_q|`. -/
def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ q : Fin m, |v q|

theorem l1Norm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun q _ => abs_nonneg (v q)

/-- Hölder `ℓ¹–ℓ^∞`: `|u ⬝ v| ≤ ‖u‖₁ ε` when `|v_q| ≤ ε` for all `q`. -/
theorem abs_dotProduct_le_l1Norm_mul {m : ℕ} (u v : Fin m → ℝ) (ε : ℝ)
    (hv : ∀ q, |v q| ≤ ε) :
    |dotProduct u v| ≤ l1Norm u * ε := by
  unfold dotProduct l1Norm
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv q) (abs_nonneg _)

/-- Entrywise matrix bound: `|(M c)_q| ≤ ε ‖c‖₁` when `|M_{q,r}| ≤ ε`. -/
theorem abs_mulVec_le_of_entry_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (c : Fin m → ℝ)
    (ε : ℝ) (hM : ∀ q r, |M q r| ≤ ε) (q : Fin m) :
    |M.mulVec c q| ≤ ε * l1Norm c := by
  have h := abs_dotProduct_le_l1Norm_mul c (fun r => M q r) ε (fun r => hM q r)
  simpa [Matrix.mulVec, dotProduct_comm, mul_comm] using h

/-- **Perturbation bound for approximate PDDO**:
if `|m_i(q) - m̃_q| ≤ εm`, `|A_i(q,r) - Ã_{q,r}| ≤ εA` and `Ã c̃ = m̃`, then
`|D^b f(x_i) - bᵀ c̃| ≤ ‖a_i‖₁ (εm + εA ‖c̃‖₁)`. -/
theorem perturbed_pddo_error_bound
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ)
    (Atil : Matrix (Fin m) (Fin m) ℝ) (mtil ctil : Fin m → ℝ)
    (hc : Atil.mulVec ctil = mtil)
    (εm εA : ℝ)
    (hm : ∀ q, |momentVector sys f i q - mtil q| ≤ εm)
    (hA : ∀ q r, |shapeMatrix sys i q r - Atil q r| ≤ εA) :
    |pddoOperator sys i cert b f - dotProduct b ctil| ≤
      l1Norm (pddoCoeffs sys i cert b) * (εm + εA * l1Norm ctil) := by
  rw [perturbed_pddo_error_identity sys i cert b f Atil mtil ctil hc]
  refine abs_dotProduct_le_l1Norm_mul _ _ _ fun q => ?_
  have hAq : |(Atil - shapeMatrix sys i).mulVec ctil q| ≤ εA * l1Norm ctil := by
    refine abs_mulVec_le_of_entry_le _ _ _ (fun q r => ?_) q
    rw [Matrix.sub_apply, abs_sub_comm]
    exact hA q r
  calc
    |((momentVector sys f i - mtil) + (Atil - shapeMatrix sys i).mulVec ctil) q|
        = |(momentVector sys f i q - mtil q) + (Atil - shapeMatrix sys i).mulVec ctil q| := rfl
    _ ≤ |momentVector sys f i q - mtil q| + |(Atil - shapeMatrix sys i).mulVec ctil q| :=
        abs_add_le _ _
    _ ≤ εm + εA * l1Norm ctil := add_le_add (hm q) hAq

/-- Explicit right-inverse certificate for an approximate (possibly non-symmetric)
shape matrix `Ã`. -/
structure ApproxShapeInverse {m : ℕ} (Atil : Matrix (Fin m) (Fin m) ℝ) where
  invMatrix : Matrix (Fin m) (Fin m) ℝ
  right_inverse : Atil * invMatrix = 1

/-- Approximate PDDO derivative `D̃^b = bᵀ Ã⁻¹ m̃`. -/
def approxPddoOperator {m : ℕ} {Atil : Matrix (Fin m) (Fin m) ℝ}
    (inv : ApproxShapeInverse Atil) (b mtil : Fin m → ℝ) : ℝ :=
  dotProduct b (inv.invMatrix.mulVec mtil)

theorem ApproxShapeInverse.mulVec_solve {m : ℕ} {Atil : Matrix (Fin m) (Fin m) ℝ}
    (inv : ApproxShapeInverse Atil) (mtil : Fin m → ℝ) :
    Atil.mulVec (inv.invMatrix.mulVec mtil) = mtil := by
  rw [Matrix.mulVec_mulVec, inv.right_inverse, Matrix.one_mulVec]

/-! ### Kernel-level error bounds -/

/-- **Moment-vector error from kernel error**: if the effective NUFFT kernel approximates
the direct moment kernel `w_{ij} P_q(ξ_{ij})` within `εK` for every `j`, then
`|m_i(q) - m̃_i(q)| ≤ εK ∑_j V_j |f_j|`. -/
theorem momentVector_sub_nufft_abs_le
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (sys : PDDOSystem ι m E) (tr : NUFFTTransfer ι G) (Km : Fin m → G → ℝ)
    (f : ι → ℝ) (i : ι) (q : Fin m) (εK : ℝ)
    (hK : ∀ j, |sys.weight i j * sys.basis q (bond sys i j) -
      effectiveKernel tr (Km q) i j| ≤ εK) :
    |momentVector sys f i q - nufftMomentVector tr Km sys.vol f i q| ≤
      εK * ∑ j : ι, sys.vol j * |f j| := by
  unfold nufftMomentVector
  rw [nufftCorr_eq_effectiveKernel, momentVector_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h : f j * sys.weight i j * sys.vol j * sys.basis q (bond sys i j) -
      effectiveKernel tr (Km q) i j * (sys.vol j * f j) =
      (sys.weight i j * sys.basis q (bond sys i j) - effectiveKernel tr (Km q) i j) *
        (sys.vol j * f j) := by ring
  rw [h, abs_mul, abs_mul, abs_of_nonneg (sys.vol_nonneg j)]
  exact mul_le_mul_of_nonneg_right (hK j) (mul_nonneg (sys.vol_nonneg j) (abs_nonneg _))

/-- **Shape-matrix error from kernel error**: if the effective NUFFT kernel approximates
`w_{ij} P_q(ξ_{ij}) P_r(ξ_{ij})` within `εK` for every `j`, then
`|A_i(q,r) - Ã_i(q,r)| ≤ εK ∑_j V_j`. -/
theorem shapeMatrix_sub_nufft_abs_le
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (sys : PDDOSystem ι m E) (tr : NUFFTTransfer ι G) (KA : Fin m → Fin m → G → ℝ)
    (i : ι) (q r : Fin m) (εK : ℝ)
    (hK : ∀ j, |sys.weight i j * sys.basis q (bond sys i j) * sys.basis r (bond sys i j) -
      effectiveKernel tr (KA q r) i j| ≤ εK) :
    |shapeMatrix sys i q r - nufftShapeMatrix tr KA sys.vol i q r| ≤
      εK * ∑ j : ι, sys.vol j := by
  unfold nufftShapeMatrix
  rw [Matrix.of_apply, nufftCorr_eq_effectiveKernel, shapeMatrix_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h : sys.weight i j * sys.vol j * sys.basis q (bond sys i j) *
        sys.basis r (bond sys i j) - effectiveKernel tr (KA q r) i j * (sys.vol j * 1) =
      (sys.weight i j * sys.basis q (bond sys i j) * sys.basis r (bond sys i j) -
        effectiveKernel tr (KA q r) i j) * sys.vol j := by ring
  rw [h, abs_mul, abs_of_nonneg (sys.vol_nonneg j)]
  exact mul_le_mul_of_nonneg_right (hK j) (sys.vol_nonneg j)

/-! ### Interpolation error of the effective kernel -/

/-- Nonnegative partition-of-unity transfer weights `W(y) ≥ 0`, `∑_y W(y) = 1`, supported in the
ball of radius `h` around the point `x` (`W(y) ≠ 0 → ‖x - g_y‖ ≤ h`). -/
structure LocalPartitionOfUnity {G : Type*} [Fintype G] {E : Type*} [SeminormedAddCommGroup E]
    (gridPos : G → E) (W : G → ℝ) (x : E) (h : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ W y
  sum_eq_one : ∑ y : G, W y = 1
  support : ∀ y, W y ≠ 0 → ‖x - gridPos y‖ ≤ h

/-- **Effective-kernel interpolation error**: with nonnegative partition-of-unity spreading
weights of radius `hS` around `x_j`, interpolation weights of radius `hT` around `x_i`, grid
kernel samples `K(y - z) = κ(g_y - g_z)` on the active stencil, and an `L`-Lipschitz kernel
profile `κ`, `|κ(x_j - x_i) - K̃(i, j)| ≤ L (hS + hT)`. -/
theorem effectiveKernel_lipschitz_error
    {ι : Type*} {G : Type*} [Fintype G] [AddCommGroup G] {E : Type*} [SeminormedAddCommGroup E]
    (tr : NUFFTTransfer ι G) (gridPos : G → E) (K : G → ℝ) (κ : E → ℝ)
    (i j : ι) (xi xj : E) (hS hT L : ℝ) (hL : 0 ≤ L)
    (hspread : LocalPartitionOfUnity gridPos (tr.spread j) xj hS)
    (hinterp : LocalPartitionOfUnity gridPos (tr.interp i) xi hT)
    (hgrid : ∀ y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      K (y - z) = κ (gridPos y - gridPos z))
    (hLip : ∀ u v, |κ u - κ v| ≤ L * ‖u - v‖) :
    |κ (xj - xi) - effectiveKernel tr K i j| ≤ L * (hS + hT) := by
  have hone : κ (xj - xi) =
      ∑ z : G, ∑ y : G, tr.interp i z * κ (xj - xi) * tr.spread j y := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hspread.sum_eq_one, hinterp.sum_eq_one]
    ring
  have hbound : L * (hS + hT) =
      ∑ z : G, ∑ y : G, tr.interp i z * (L * (hS + hT)) * tr.spread j y := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hspread.sum_eq_one, hinterp.sum_eq_one]
    ring
  unfold effectiveKernel
  rw [hone, ← Finset.sum_sub_distrib, hbound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hfac : tr.interp i z * κ (xj - xi) * tr.spread j y - tr.interp i z * K (y - z) * tr.spread j y =
      tr.interp i z * tr.spread j y * (κ (xj - xi) - K (y - z)) := by ring
  have hTS : 0 ≤ tr.interp i z * tr.spread j y :=
    mul_nonneg (hinterp.nonneg z) (hspread.nonneg y)
  rw [hfac, abs_mul, abs_of_nonneg hTS]
  have hrhs : tr.interp i z * (L * (hS + hT)) * tr.spread j y =
      tr.interp i z * tr.spread j y * (L * (hS + hT)) := by ring
  rw [hrhs]
  by_cases hz : tr.interp i z = 0
  · simp [hz]
  by_cases hy : tr.spread j y = 0
  · simp [hy]
  refine mul_le_mul_of_nonneg_left ?_ hTS
  rw [hgrid y z hz hy]
  have hdist : ‖(xj - xi) - (gridPos y - gridPos z)‖ ≤ hS + hT := by
    have heq : (xj - xi) - (gridPos y - gridPos z) = (xj - gridPos y) - (xi - gridPos z) := by
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (hspread.support y hy) (hinterp.support z hz))
  exact (hLip _ _).trans (mul_le_mul_of_nonneg_left hdist hL)

/-! ### Main NUFFT-PDDO error bound -/

/-- **NUFFT-PDDO Error Bound (非均匀粒子 NUFFT-PDDO 误差界)**.

Non-uniform particles `x_j ∈ E` with translation-invariant weight `w_{ij} = ω(ξ_{ij})` are
spread to / interpolated from a background grid `G` by nonnegative partition-of-unity weights
of radii `hS` (spreading, around every `x_j`) and `hT` (interpolation, around `x_i`). The grid
kernels sample the moment and shape profiles `P_q ω`, `P_q P_r ω` on the active stencil, and
these profiles are `Lm`- and `LA`-Lipschitz. Then the NUFFT-PDDO derivative
`D̃^b f(x_i) = bᵀ Ã_i⁻¹ m̃_i` (with any right inverse of the NUFFT shape matrix `Ã_i`) satisfies
`|D^b f(x_i) - D̃^b f(x_i)| ≤ ‖a_i‖₁ (hS + hT) (Lm ∑_j V_j |f_j| + LA (∑_j V_j) ‖c̃‖₁)`
with `a_i = A_i⁻¹ b` and `c̃ = Ã_i⁻¹ m̃_i`. -/
theorem nufft_pddo_error_bound
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ)
    (tr : NUFFTTransfer ι G) (gridPos : G → E)
    (ω : E → ℝ) (hw : ∀ j, sys.weight i j = ω (bond sys i j))
    (Km : Fin m → G → ℝ) (KA : Fin m → Fin m → G → ℝ)
    (hS hT Lm LA : ℝ) (hLm : 0 ≤ Lm) (hLA : 0 ≤ LA)
    (hspread : ∀ j, LocalPartitionOfUnity gridPos (tr.spread j) (sys.pos j) hS)
    (hinterp : LocalPartitionOfUnity gridPos (tr.interp i) (sys.pos i) hT)
    (hgridM : ∀ q j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      Km q (y - z) = sys.basis q (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hgridA : ∀ q r j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      KA q r (y - z) = sys.basis q (gridPos y - gridPos z) *
        sys.basis r (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hLipM : ∀ q u v, |sys.basis q u * ω u - sys.basis q v * ω v| ≤ Lm * ‖u - v‖)
    (hLipA : ∀ q r u v, |sys.basis q u * sys.basis r u * ω u -
      sys.basis q v * sys.basis r v * ω v| ≤ LA * ‖u - v‖)
    (inv : ApproxShapeInverse (nufftShapeMatrix tr KA sys.vol i)) :
    |pddoOperator sys i cert b f -
        approxPddoOperator inv b (nufftMomentVector tr Km sys.vol f i)| ≤
      l1Norm (pddoCoeffs sys i cert b) * ((hS + hT) *
        (Lm * ∑ j : ι, sys.vol j * |f j| +
          LA * (∑ j : ι, sys.vol j) *
            l1Norm (inv.invMatrix.mulVec (nufftMomentVector tr Km sys.vol f i)))) := by
  set mtil := nufftMomentVector tr Km sys.vol f i
  set ctil := inv.invMatrix.mulVec mtil
  have hm : ∀ q, |momentVector sys f i q - mtil q| ≤
      (Lm * (hS + hT)) * ∑ j : ι, sys.vol j * |f j| := by
    intro q
    refine momentVector_sub_nufft_abs_le sys tr Km f i q _ fun j => ?_
    have h := effectiveKernel_lipschitz_error tr gridPos (Km q)
      (fun u => sys.basis q u * ω u) i j (sys.pos i) (sys.pos j) hS hT Lm hLm
      (hspread j) hinterp (fun y z hz hy => hgridM q j y z hz hy) (hLipM q)
    have hk : sys.weight i j * sys.basis q (bond sys i j) =
        sys.basis q (sys.pos j - sys.pos i) * ω (sys.pos j - sys.pos i) := by
      rw [hw j, mul_comm]; rfl
    rw [hk]
    exact h
  have hA : ∀ q r, |shapeMatrix sys i q r - nufftShapeMatrix tr KA sys.vol i q r| ≤
      (LA * (hS + hT)) * ∑ j : ι, sys.vol j := by
    intro q r
    refine shapeMatrix_sub_nufft_abs_le sys tr KA i q r _ fun j => ?_
    have h := effectiveKernel_lipschitz_error tr gridPos (KA q r)
      (fun u => sys.basis q u * sys.basis r u * ω u) i j (sys.pos i) (sys.pos j) hS hT LA hLA
      (hspread j) hinterp (fun y z hz hy => hgridA q r j y z hz hy) (hLipA q r)
    have hk : sys.weight i j * sys.basis q (bond sys i j) * sys.basis r (bond sys i j) =
        sys.basis q (sys.pos j - sys.pos i) * sys.basis r (sys.pos j - sys.pos i) *
          ω (sys.pos j - sys.pos i) := by
      rw [hw j]; unfold bond; ring
    rw [hk]
    exact h
  have hbound := perturbed_pddo_error_bound sys i cert b f
    (nufftShapeMatrix tr KA sys.vol i) mtil ctil (inv.mulVec_solve mtil) _ _ hm hA
  unfold approxPddoOperator
  refine hbound.trans (le_of_eq ?_)
  ring

/-- **Zero-radius exactness**: when every particle sits on its transfer nodes (`hS = hT = 0`,
e.g. particles coinciding with grid nodes), NUFFT-PDDO reproduces direct PDDO exactly. -/
theorem nufft_pddo_exact_of_zero_radius
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ)
    (tr : NUFFTTransfer ι G) (gridPos : G → E)
    (ω : E → ℝ) (hw : ∀ j, sys.weight i j = ω (bond sys i j))
    (Km : Fin m → G → ℝ) (KA : Fin m → Fin m → G → ℝ)
    (Lm LA : ℝ) (hLm : 0 ≤ Lm) (hLA : 0 ≤ LA)
    (hspread : ∀ j, LocalPartitionOfUnity gridPos (tr.spread j) (sys.pos j) 0)
    (hinterp : LocalPartitionOfUnity gridPos (tr.interp i) (sys.pos i) 0)
    (hgridM : ∀ q j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      Km q (y - z) = sys.basis q (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hgridA : ∀ q r j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      KA q r (y - z) = sys.basis q (gridPos y - gridPos z) *
        sys.basis r (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hLipM : ∀ q u v, |sys.basis q u * ω u - sys.basis q v * ω v| ≤ Lm * ‖u - v‖)
    (hLipA : ∀ q r u v, |sys.basis q u * sys.basis r u * ω u -
      sys.basis q v * sys.basis r v * ω v| ≤ LA * ‖u - v‖)
    (inv : ApproxShapeInverse (nufftShapeMatrix tr KA sys.vol i)) :
    pddoOperator sys i cert b f =
      approxPddoOperator inv b (nufftMomentVector tr Km sys.vol f i) := by
  have h := nufft_pddo_error_bound sys i cert b f tr gridPos ω hw Km KA 0 0 Lm LA hLm hLA
    hspread hinterp hgridM hgridA hLipM hLipA inv
  simp only [add_zero, zero_mul, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-! ### Second-order `O((hS + hT)²)` error bound for linear-reproducing transfers -/

/-- Nonnegative partition-of-unity transfer weights that also reproduce linear coordinates:
`∑_y W(y) • g_y = x` (e.g. hat / B-spline / symmetric interpolation stencils). -/
structure LinearReproducingTransfer {G : Type*} [Fintype G]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (gridPos : G → E) (W : G → ℝ) (x : E) (h : ℝ) : Prop
    extends LocalPartitionOfUnity gridPos W x h where
  first_moment : ∑ y : G, W y • gridPos y = x

/-- **Second-order effective-kernel interpolation error**:
when spreading and interpolation reproduce linear functions (`∑_y S_j(y) g_y = x_j`,
`∑_z T_i(z) g_z = x_i`) and `κ` admits a linear approximation `ℓ` at `xj - xi` with quadratic
remainder `|κ(xj - xi) - κ(v) - ℓ((xj - xi) - v)| ≤ C2 ‖(xj - xi) - v‖²`, the first-order
error cancels identically and `|κ(xj - xi) - K̃(i, j)| ≤ C2 (hS + hT)²`. -/
theorem effectiveKernel_quadratic_error
    {ι : Type*} {G : Type*} [Fintype G] [AddCommGroup G]
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (tr : NUFFTTransfer ι G) (gridPos : G → E) (K : G → ℝ) (κ : E → ℝ)
    (i j : ι) (xi xj : E) (hS hT C2 : ℝ) (hC2 : 0 ≤ C2)
    (hspread : LinearReproducingTransfer gridPos (tr.spread j) xj hS)
    (hinterp : LinearReproducingTransfer gridPos (tr.interp i) xi hT)
    (hgrid : ∀ y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      K (y - z) = κ (gridPos y - gridPos z))
    (ℓ : E →ₗ[ℝ] ℝ)
    (hquad : ∀ v, |κ (xj - xi) - κ v - ℓ ((xj - xi) - v)| ≤ C2 * ‖(xj - xi) - v‖ ^ 2) :
    |κ (xj - xi) - effectiveKernel tr K i j| ≤ C2 * (hS + hT) ^ 2 := by
  have hmoment_zero :
      ∑ z : G, ∑ y : G,
        (tr.interp i z * tr.spread j y) • ((xj - xi) - (gridPos y - gridPos z)) = 0 := by
    have hsum1 :
        ∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • (xj - xi) = xj - xi := by
      simp only [← Finset.sum_smul, ← Finset.mul_sum, hspread.sum_eq_one, mul_one,
        hinterp.sum_eq_one, one_smul]
    have hsum2 :
        ∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • gridPos y = xj := by
      calc
        ∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • gridPos y
            = ∑ z : G, tr.interp i z • ∑ y : G, tr.spread j y • gridPos y := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [mul_smul]
        _ = (∑ z : G, tr.interp i z) • xj := by
              rw [hspread.first_moment, ← Finset.sum_smul]
        _ = xj := by rw [hinterp.sum_eq_one, one_smul]
    have hsum3 :
        ∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • gridPos z = xi := by
      calc
        ∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • gridPos z
            = ∑ z : G, (tr.interp i z * ∑ y : G, tr.spread j y) • gridPos z := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.sum_smul, ← Finset.mul_sum]
        _ = ∑ z : G, tr.interp i z • gridPos z := by
              refine Finset.sum_congr rfl fun z _ => by rw [hspread.sum_eq_one, mul_one]
        _ = xi := hinterp.first_moment
    have hsplit :
        ∑ z : G, ∑ y : G,
          (tr.interp i z * tr.spread j y) • ((xj - xi) - (gridPos y - gridPos z)) =
        (∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • (xj - xi)) -
        ((∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • gridPos y) -
         (∑ z : G, ∑ y : G, (tr.interp i z * tr.spread j y) • gridPos z)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hsum1, hsum2, hsum3, sub_self]
  have hlin_zero :
      ∑ z : G, ∑ y : G,
        tr.interp i z * tr.spread j y * ℓ ((xj - xi) - (gridPos y - gridPos z)) = 0 := by
    have hmap : ℓ (∑ z : G, ∑ y : G,
        (tr.interp i z * tr.spread j y) • ((xj - xi) - (gridPos y - gridPos z))) = 0 := by
      rw [hmoment_zero, map_zero]
    simpa only [map_sum, map_smul, smul_eq_mul] using hmap
  have hone : κ (xj - xi) =
      ∑ z : G, ∑ y : G, tr.interp i z * tr.spread j y * κ (xj - xi) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hspread.sum_eq_one, hinterp.sum_eq_one]
    ring
  have hbound : C2 * (hS + hT) ^ 2 =
      ∑ z : G, ∑ y : G, tr.interp i z * tr.spread j y * (C2 * (hS + hT) ^ 2) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hspread.sum_eq_one, hinterp.sum_eq_one]
    ring
  have hdiff : κ (xj - xi) - effectiveKernel tr K i j =
      ∑ z : G, ∑ y : G, tr.interp i z * tr.spread j y *
        (κ (xj - xi) - K (y - z) - ℓ ((xj - xi) - (gridPos y - gridPos z))) := by
    unfold effectiveKernel
    calc
      κ (xj - xi) - ∑ z : G, ∑ y : G, tr.interp i z * K (y - z) * tr.spread j y
          = (∑ z : G, ∑ y : G, tr.interp i z * tr.spread j y * κ (xj - xi)) -
            (∑ z : G, ∑ y : G, tr.interp i z * K (y - z) * tr.spread j y) -
            (∑ z : G, ∑ y : G,
              tr.interp i z * tr.spread j y * ℓ ((xj - xi) - (gridPos y - gridPos z))) := by
            rw [← hone, hlin_zero, sub_zero]
      _ = ∑ z : G, ∑ y : G, tr.interp i z * tr.spread j y *
            (κ (xj - xi) - K (y - z) - ℓ ((xj - xi) - (gridPos y - gridPos z))) := by
            simp only [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
            ring
  rw [hdiff, hbound]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hTS : 0 ≤ tr.interp i z * tr.spread j y :=
    mul_nonneg (hinterp.nonneg z) (hspread.nonneg y)
  rw [abs_mul, abs_of_nonneg hTS]
  by_cases hz : tr.interp i z = 0
  · simp [hz]
  by_cases hy : tr.spread j y = 0
  · simp [hy]
  refine mul_le_mul_of_nonneg_left ?_ hTS
  rw [hgrid y z hz hy]
  have hdist : ‖(xj - xi) - (gridPos y - gridPos z)‖ ≤ hS + hT := by
    have heq : (xj - xi) - (gridPos y - gridPos z) = (xj - gridPos y) - (xi - gridPos z) := by
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (hspread.support y hy) (hinterp.support z hz))
  have hsq : ‖(xj - xi) - (gridPos y - gridPos z)‖ ^ 2 ≤ (hS + hT) ^ 2 := by
    have hnn : 0 ≤ ‖(xj - xi) - (gridPos y - gridPos z)‖ := norm_nonneg _
    nlinarith
  exact (hquad _).trans (mul_le_mul_of_nonneg_left hsq hC2)

/-- **Second-Order NUFFT-PDDO Error Bound (二阶线性精确插值 NUFFT-PDDO 误差界)**:
under linear-reproducing spreading / interpolation weights and quadratic Taylor bounds on the
moment and shape kernel profiles, the NUFFT-PDDO error is `O((hS + hT)²)`. -/
theorem nufft_pddo_quadratic_error_bound
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (sys : PDDOSystem ι m E) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℝ)
    (tr : NUFFTTransfer ι G) (gridPos : G → E)
    (ω : E → ℝ) (hw : ∀ j, sys.weight i j = ω (bond sys i j))
    (Km : Fin m → G → ℝ) (KA : Fin m → Fin m → G → ℝ)
    (hS hT C2m C2A : ℝ) (hC2m : 0 ≤ C2m) (hC2A : 0 ≤ C2A)
    (hspread : ∀ j, LinearReproducingTransfer gridPos (tr.spread j) (sys.pos j) hS)
    (hinterp : LinearReproducingTransfer gridPos (tr.interp i) (sys.pos i) hT)
    (hgridM : ∀ q j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      Km q (y - z) = sys.basis q (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hgridA : ∀ q r j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      KA q r (y - z) = sys.basis q (gridPos y - gridPos z) *
        sys.basis r (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hquadM : ∀ q j, ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ v,
      |sys.basis q (bond sys i j) * ω (bond sys i j) - sys.basis q v * ω v -
        ℓ (bond sys i j - v)| ≤ C2m * ‖bond sys i j - v‖ ^ 2)
    (hquadA : ∀ q r j, ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ v,
      |sys.basis q (bond sys i j) * sys.basis r (bond sys i j) * ω (bond sys i j) -
        sys.basis q v * sys.basis r v * ω v - ℓ (bond sys i j - v)| ≤
        C2A * ‖bond sys i j - v‖ ^ 2)
    (inv : ApproxShapeInverse (nufftShapeMatrix tr KA sys.vol i)) :
    |pddoOperator sys i cert b f -
        approxPddoOperator inv b (nufftMomentVector tr Km sys.vol f i)| ≤
      l1Norm (pddoCoeffs sys i cert b) * ((hS + hT) ^ 2 *
        (C2m * ∑ j : ι, sys.vol j * |f j| +
          C2A * (∑ j : ι, sys.vol j) *
            l1Norm (inv.invMatrix.mulVec (nufftMomentVector tr Km sys.vol f i)))) := by
  set mtil := nufftMomentVector tr Km sys.vol f i
  set ctil := inv.invMatrix.mulVec mtil
  have hm : ∀ q, |momentVector sys f i q - mtil q| ≤
      (C2m * (hS + hT) ^ 2) * ∑ j : ι, sys.vol j * |f j| := by
    intro q
    refine momentVector_sub_nufft_abs_le sys tr Km f i q _ fun j => ?_
    rcases hquadM q j with ⟨ℓ, hℓ⟩
    have h := effectiveKernel_quadratic_error tr gridPos (Km q)
      (fun u => sys.basis q u * ω u) i j (sys.pos i) (sys.pos j) hS hT C2m hC2m
      (hspread j) hinterp (fun y z hz hy => hgridM q j y z hz hy) ℓ hℓ
    have hk : sys.weight i j * sys.basis q (bond sys i j) =
        sys.basis q (sys.pos j - sys.pos i) * ω (sys.pos j - sys.pos i) := by
      rw [hw j, mul_comm]; rfl
    rw [hk]
    exact h
  have hA : ∀ q r, |shapeMatrix sys i q r - nufftShapeMatrix tr KA sys.vol i q r| ≤
      (C2A * (hS + hT) ^ 2) * ∑ j : ι, sys.vol j := by
    intro q r
    refine shapeMatrix_sub_nufft_abs_le sys tr KA i q r _ fun j => ?_
    rcases hquadA q r j with ⟨ℓ, hℓ⟩
    have h := effectiveKernel_quadratic_error tr gridPos (KA q r)
      (fun u => sys.basis q u * sys.basis r u * ω u) i j (sys.pos i) (sys.pos j) hS hT C2A hC2A
      (hspread j) hinterp (fun y z hz hy => hgridA q r j y z hz hy) ℓ hℓ
    have hk : sys.weight i j * sys.basis q (bond sys i j) * sys.basis r (bond sys i j) =
        sys.basis q (sys.pos j - sys.pos i) * sys.basis r (sys.pos j - sys.pos i) *
          ω (sys.pos j - sys.pos i) := by
      rw [hw j]; unfold bond; ring
    rw [hk]
    exact h
  have hbound := perturbed_pddo_error_bound sys i cert b f
    (nufftShapeMatrix tr KA sys.vol i) mtil ctil (inv.mulVec_solve mtil) _ _ hm hA
  unfold approxPddoOperator
  refine hbound.trans (le_of_eq ?_)
  ring

/-! ### Coercivity preservation of the NUFFT shape matrix -/

/-- Cauchy-Schwarz norm comparison: `‖v‖₁² ≤ m · (v · v)` on `ℝ^m`. -/
theorem l1Norm_sq_le_card_mul_dotProduct {m : ℕ} (v : Fin m → ℝ) :
    (l1Norm v) ^ 2 ≤ (m : ℝ) * dotProduct v v := by
  have h := dotProduct_sq_le (fun _ : Fin m => (1 : ℝ)) (fun q => |v q|)
  have h1 : dotProduct (fun _ : Fin m => (1 : ℝ)) (fun q => |v q|) = l1Norm v := by
    unfold dotProduct l1Norm
    simp
  have h2 : dotProduct (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin m => (1 : ℝ)) = (m : ℝ) := by
    unfold dotProduct
    simp
  have h3 : dotProduct (fun q : Fin m => |v q|) (fun q => |v q|) = dotProduct v v := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun q _ => by rw [← sq, ← sq, sq_abs]
  rw [h1, h2, h3] at h
  exact h

/-- Quadratic-form bound from entrywise matrix bound:
if `|M_{q,r}| ≤ ε` with `0 ≤ ε`, then `|vᵀ M v| ≤ m ε (v · v)`. -/
theorem abs_quadForm_le_of_entry_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hM : ∀ q r, |M q r| ≤ ε) :
    |dotProduct v (M.mulVec v)| ≤ (m : ℝ) * ε * dotProduct v v := by
  have h1 : |dotProduct v (M.mulVec v)| ≤ l1Norm v * (ε * l1Norm v) :=
    abs_dotProduct_le_l1Norm_mul v (M.mulVec v) (ε * l1Norm v)
      (abs_mulVec_le_of_entry_le M v ε hM)
  have h2 : l1Norm v * (ε * l1Norm v) = ε * (l1Norm v) ^ 2 := by ring
  have h3 : ε * (l1Norm v) ^ 2 ≤ ε * ((m : ℝ) * dotProduct v v) :=
    mul_le_mul_of_nonneg_left (l1Norm_sq_le_card_mul_dotProduct v) hε
  calc
    |dotProduct v (M.mulVec v)| ≤ ε * (l1Norm v) ^ 2 := by linarith
    _ ≤ ε * ((m : ℝ) * dotProduct v v) := h3
    _ = (m : ℝ) * ε * dotProduct v v := by ring

/-- **Coercivity preservation under matrix perturbation**:
if `A_i` is `λ_min`-coercive and `|A_i(q,r) - Ã_{q,r}| ≤ εA` (`0 ≤ εA`), then `Ã` satisfies
`(λ_min - m εA) (v · v) ≤ vᵀ Ã v` for all `v ∈ ℝ^m`. -/
theorem nufft_shapeMatrix_coercive
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [AddCommGroup E]
    (sys : PDDOSystem ι m E) (i : ι)
    (Atil : Matrix (Fin m) (Fin m) ℝ)
    (lamMin εA : ℝ) (hεA : 0 ≤ εA)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (hA : ∀ q r, |shapeMatrix sys i q r - Atil q r| ≤ εA)
    (v : Fin m → ℝ) :
    (lamMin - (m : ℝ) * εA) * dotProduct v v ≤ dotProduct v (Atil.mulVec v) := by
  have hpert : |dotProduct v ((shapeMatrix sys i - Atil).mulVec v)| ≤
      (m : ℝ) * εA * dotProduct v v :=
    abs_quadForm_le_of_entry_le (shapeMatrix sys i - Atil) v εA hεA fun q r => by
      simpa [Matrix.sub_apply] using hA q r
  have hsplit : dotProduct v ((shapeMatrix sys i - Atil).mulVec v) =
      dotProduct v ((shapeMatrix sys i).mulVec v) - dotProduct v (Atil.mulVec v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hsplit] at hpert
  have hle := (abs_le.mp hpert).2
  have hc := hcoerc v
  linarith

/-- **Coercivity preservation for Lipschitz NUFFT shape matrix**:
when `A_i` is `λ_min`-coercive, the NUFFT shape matrix `Ã_i` satisfies
`(λ_min - m · LA (hS + hT) ∑_j V_j) (v · v) ≤ vᵀ Ã_i v` for all `v ∈ ℝ^m`. -/
theorem nufft_shapeMatrix_coercive_of_lipschitz
    {ι : Type*} [Fintype ι] {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {G : Type*} [Fintype G] [AddCommGroup G]
    (sys : PDDOSystem ι m E) (i : ι)
    (tr : NUFFTTransfer ι G) (gridPos : G → E)
    (ω : E → ℝ) (hw : ∀ j, sys.weight i j = ω (bond sys i j))
    (KA : Fin m → Fin m → G → ℝ)
    (hS hT LA lamMin : ℝ) (hh : 0 ≤ hS + hT) (hLA : 0 ≤ LA)
    (hspread : ∀ j, LocalPartitionOfUnity gridPos (tr.spread j) (sys.pos j) hS)
    (hinterp : LocalPartitionOfUnity gridPos (tr.interp i) (sys.pos i) hT)
    (hgridA : ∀ q r j y z, tr.interp i z ≠ 0 → tr.spread j y ≠ 0 →
      KA q r (y - z) = sys.basis q (gridPos y - gridPos z) *
        sys.basis r (gridPos y - gridPos z) * ω (gridPos y - gridPos z))
    (hLipA : ∀ q r u v, |sys.basis q u * sys.basis r u * ω u -
      sys.basis q v * sys.basis r v * ω v| ≤ LA * ‖u - v‖)
    (hcoerc : ∀ v : Fin m → ℝ, lamMin * dotProduct v v ≤ dotProduct v ((shapeMatrix sys i).mulVec v))
    (v : Fin m → ℝ) :
    (lamMin - (m : ℝ) * ((LA * (hS + hT)) * ∑ j : ι, sys.vol j)) * dotProduct v v ≤
      dotProduct v ((nufftShapeMatrix tr KA sys.vol i).mulVec v) := by
  have hvol : 0 ≤ ∑ j : ι, sys.vol j := Finset.sum_nonneg fun j _ => sys.vol_nonneg j
  have hεA : 0 ≤ (LA * (hS + hT)) * ∑ j : ι, sys.vol j :=
    mul_nonneg (mul_nonneg hLA hh) hvol
  refine nufft_shapeMatrix_coercive sys i (nufftShapeMatrix tr KA sys.vol i) lamMin _ hεA hcoerc
    (fun q r => ?_) v
  refine shapeMatrix_sub_nufft_abs_le sys tr KA i q r _ fun j => ?_
  have h := effectiveKernel_lipschitz_error tr gridPos (KA q r)
    (fun u => sys.basis q u * sys.basis r u * ω u) i j (sys.pos i) (sys.pos j) hS hT LA hLA
    (hspread j) hinterp (fun y z hz hy => hgridA q r j y z hz hy) (hLipA q r)
  have hk : sys.weight i j * sys.basis q (bond sys i j) * sys.basis r (bond sys i j) =
      sys.basis q (sys.pos j - sys.pos i) * sys.basis r (sys.pos j - sys.pos i) *
        ω (sys.pos j - sys.pos i) := by
    rw [hw j]; unfold bond; ring
  rw [hk]
  exact h

end FFTPDDO
end PeriLean
