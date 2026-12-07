import PeriLean.FFTPDDO.PDE

/-!
# 2D/3D Tensor-Product DFT & Exact FFT-PDDO Equivalence (二维/三维张量积 FFT-PDDO 精确等价)

This module generalizes the 1D `ZMod n` exact-equivalence theorem of `FFT.lean` to tensor-product
background grids `ZMod nx × ZMod ny` (2D) and `ZMod nx × ZMod ny × ZMod nz` (3D).

The proof is organized around an abstract *DFT pairing* `DFTPairing G` on a finite additive
commutative group `G`: a kernel `ker x k` that is multiplicative in `x`, unitary
(`star (ker a k) = ker (-a) k`) and satisfies root-of-unity orthogonality. On any such pairing we
prove, once:
1. DFT/IDFT inversion (`idftG_dftG`) and injectivity of the DFT.
2. The circular convolution theorem (`dftG_convG`, `convG_eq_idftG_mul`).
3. Reflection-conjugation for real kernels (`dftG_reflect_real`).
4. Exact FFT formulas for `m_i`, `A_i` and zero-error FFT-PDDO equivalence
   (`fftG_pddo_exact_equivalence`), plus PDE operator / BVP / time-marching equivalences.

The 1D kernel `dftKernel n` is a pairing (`zmodPairing`), and pairings are closed under
products (`prodPairing`), whose DFT factors into row-column 1D transforms (`prodPairing_dftG`,
`prodPairing_idftG`). The 2D/3D transforms `dft2`, `idft2`, `dft3`, `idft3` are *defined* as
iterated 1D `dft`/`idft` (the tensor-product FFT algorithm), and the main theorems
`fft2_pddo_exact_equivalence` / `fft3_pddo_exact_equivalence` are stated in those terms.

Finally, multivariate monomial bases `P_q(ξ) = ∏_l (coord_l ξ)^{α_q(l)}` reduce the shape-matrix
kernels to multi-index sums `α_q + α_r` (`multiMonomial_shapeKernel_eq_add`), the
multi-dimensional analogue of the 1D Hankel reduction.
-/

namespace PeriLean
namespace FFTPDDO

open scoped BigOperators

/-! ## Abstract DFT pairings on finite abelian groups -/

/-- A DFT pairing `ker x k = e^{2πi ⟨x, k⟩}` on a finite additive commutative group `G`. -/
structure DFTPairing (G : Type*) [Fintype G] [AddCommGroup G] where
  ker : G → G → ℂ
  ker_add_left : ∀ a b k, ker (a + b) k = ker a k * ker b k
  ker_zero_left : ∀ k, ker 0 k = 1
  ker_symm : ∀ a b, ker a b = ker b a
  star_ker : ∀ a k, star (ker a k) = ker (-a) k
  sum_ker_of_ne : ∀ t, t ≠ 0 → ∑ k, ker t k = 0

section Generic

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem DFTPairing.sum_ker_zero (P : DFTPairing G) :
    ∑ k, P.ker 0 k = (Fintype.card G : ℂ) := by
  simp [P.ker_zero_left]

theorem card_ne_zero_complex (G : Type*) [Fintype G] [AddCommGroup G] :
    (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'

/-- DFT on `G`: `(ℱ f)(k) = ∑_j f(j) ker(-j, k)`. -/
def dftG (P : DFTPairing G) (f : G → ℂ) (k : G) : ℂ :=
  ∑ j : G, f j * P.ker (-j) k

/-- Inverse DFT on `G`: `(ℱ⁻¹ F)(j) = |G|⁻¹ ∑_k F(k) ker(j, k)`. -/
noncomputable def idftG (P : DFTPairing G) (F : G → ℂ) (j : G) : ℂ :=
  ((Fintype.card G : ℂ))⁻¹ * ∑ k : G, F k * P.ker j k

/-- Complex circular convolution on `G`. -/
def convG (K g : G → ℂ) (i : G) : ℂ :=
  ∑ j : G, K (i - j) * g j

/-- **DFT Inversion on `G`**: `ℱ⁻¹ (ℱ f) = f`. -/
theorem idftG_dftG (P : DFTPairing G) (f : G → ℂ) (j : G) :
    idftG P (dftG P f) j = f j := by
  have hcard := card_ne_zero_complex G
  unfold idftG dftG
  calc
    (Fintype.card G : ℂ)⁻¹ * ∑ k : G, (∑ l : G, f l * P.ker (-l) k) * P.ker j k
        = (Fintype.card G : ℂ)⁻¹ * ∑ k : G, ∑ l : G, f l * P.ker (j - l) k := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          have h : P.ker (j - l) k = P.ker (-l) k * P.ker j k := by
            rw [← P.ker_add_left]
            congr 1
            abel
          rw [h]
          ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ l : G, f l * ∑ k : G, P.ker (j - l) k := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (f j * (Fintype.card G : ℂ)) := by
          congr 1
          rw [Finset.sum_eq_single j]
          · rw [sub_self, P.sum_ker_zero]
          · intro l _ hlj
            rw [P.sum_ker_of_ne (j - l) (sub_ne_zero.mpr (Ne.symm hlj)), mul_zero]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
    _ = f j := by field_simp [hcard]

theorem idftG_comp_dftG (P : DFTPairing G) (f : G → ℂ) :
    idftG P (dftG P f) = f :=
  funext (idftG_dftG P f)

/-- **Inverse DFT Inversion on `G`**: `ℱ (ℱ⁻¹ F) = F`. -/
theorem dftG_idftG (P : DFTPairing G) (F : G → ℂ) (k : G) :
    dftG P (idftG P F) k = F k := by
  have hcard := card_ne_zero_complex G
  unfold dftG idftG
  calc
    ∑ j : G, ((Fintype.card G : ℂ)⁻¹ * ∑ l : G, F l * P.ker j l) * P.ker (-j) k
        = (Fintype.card G : ℂ)⁻¹ * ∑ j : G, ∑ l : G, F l * P.ker (l - k) j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          have h : P.ker (l - k) j = P.ker j l * P.ker (-j) k := by
            have hneg : P.ker (-j) k = P.ker (-k) j := by
              rw [← P.star_ker, P.ker_symm j k, P.star_ker]
            rw [hneg, P.ker_symm j l, ← P.ker_add_left]
            congr 1
            abel
          rw [h]
          ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ l : G, F l * ∑ j : G, P.ker (l - k) j := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (F k * (Fintype.card G : ℂ)) := by
          congr 1
          rw [Finset.sum_eq_single k]
          · rw [sub_self, P.sum_ker_zero]
          · intro l _ hlk
            rw [P.sum_ker_of_ne (l - k) (sub_ne_zero.mpr hlk), mul_zero]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
    _ = F k := by field_simp [hcard]

/-- The DFT on `G` is injective (no information is lost by the FFT). -/
theorem dftG_injective (P : DFTPairing G) : Function.Injective (dftG P) := by
  intro f g h
  rw [← idftG_comp_dftG P f, ← idftG_comp_dftG P g, h]

/-- The DFT on `G` is bijective with inverse `idftG P`. -/
theorem dftG_bijective (P : DFTPairing G) : Function.Bijective (dftG P) :=
  ⟨dftG_injective P, fun F => ⟨idftG P F, funext (dftG_idftG P F)⟩⟩

/-- **Circular Convolution Theorem on `G`**: `ℱ(K * g) = ℱ(K) · ℱ(g)`. -/
theorem dftG_convG (P : DFTPairing G) (K g : G → ℂ) (k : G) :
    dftG P (convG K g) k = dftG P K k * dftG P g k := by
  unfold dftG convG
  calc
    ∑ i : G, (∑ j : G, K (i - j) * g j) * P.ker (-i) k
        = ∑ i : G, ∑ j : G,
            (K (i - j) * P.ker (-(i - j)) k) * (g j * P.ker (-j) k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hker : P.ker (-i) k = P.ker (-(i - j)) k * P.ker (-j) k := by
            rw [← P.ker_add_left]
            congr 1
            abel
          rw [hker]
          ring
    _ = ∑ j : G, ∑ i : G,
            (K (i - j) * P.ker (-(i - j)) k) * (g j * P.ker (-j) k) :=
          Finset.sum_comm
    _ = ∑ j : G, (∑ s : G, K s * P.ker (-s) k) * (g j * P.ker (-j) k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          exact Fintype.sum_equiv (Equiv.subRight j)
            (fun i => K (i - j) * P.ker (-(i - j)) k)
            (fun s => K s * P.ker (-s) k)
            fun _ => rfl
    _ = (∑ s : G, K s * P.ker (-s) k) * (∑ j : G, g j * P.ker (-j) k) := by
          rw [← Finset.mul_sum]

/-- Circular convolution recovered by pointwise spectral multiplication and inverse DFT. -/
theorem convG_eq_idftG_mul (P : DFTPairing G) (K g : G → ℂ) (i : G) :
    convG K g i = idftG P (fun k => dftG P K k * dftG P g k) i := by
  rw [← idftG_dftG P (convG K g) i]
  congr 1
  funext k
  exact dftG_convG P K g k

/-- For a real kernel `K`, `ℱ(K^~) = conj(ℱ(K))` on `G`. -/
theorem dftG_reflect_real (P : DFTPairing G) (K : G → ℝ) (k : G) :
    dftG P (fun ξ => (reflect K ξ : ℂ)) k = star (dftG P (fun ξ => (K ξ : ℂ)) k) := by
  unfold dftG reflect
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun j => ?_
  simp only [Equiv.neg_apply, star_mul', P.star_ker, neg_neg, Complex.star_def,
    Complex.conj_ofReal]

/-- Real discrete convolution lifts to complex convolution on `G`. -/
theorem ofReal_discreteConv_eq_convG (K g : G → ℝ) (i : G) :
    (discreteConv K g i : ℂ) = convG (fun ξ => (K ξ : ℂ)) (fun j => (g j : ℂ)) i := by
  unfold discreteConv convG
  push_cast
  rfl

/-- **Exact FFT Formula for the PDDO Moment Vector on `G`**. -/
theorem fftG_momentVector_eq (P : DFTPairing G) {m : ℕ}
    (gsys : GridPDDOSystem G m) (f : G → ℝ) (i : G) (q : Fin m) :
    (momentVector gsys.toPDDOSystem f i q : ℂ) =
      idftG P (fun k =>
        star (dftG P (fun ξ => (momentKernel gsys q ξ : ℂ)) k) *
          dftG P (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [grid_momentVector_eq_conv, ofReal_discreteConv_eq_convG, convG_eq_idftG_mul P]
  congr 1
  funext k
  rw [dftG_reflect_real]

/-- **Exact FFT Formula for the PDDO Shape Matrix on `G`**. -/
theorem fftG_shapeMatrix_eq (P : DFTPairing G) {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G) (q r : Fin m) :
    (shapeMatrix gsys.toPDDOSystem i q r : ℂ) =
      idftG P (fun k =>
        star (dftG P (fun ξ => (shapeKernel gsys q r ξ : ℂ)) k) *
          dftG P (fun j => (gsys.chi j : ℂ)) k) i := by
  rw [grid_shapeMatrix_eq_conv, ofReal_discreteConv_eq_convG, convG_eq_idftG_mul P]
  congr 1
  funext k
  rw [dftG_reflect_real]

/-- **Exact FFT-PDDO Equivalence on any DFT pairing `G`**. -/
theorem fftG_pddo_exact_equivalence (P : DFTPairing G) {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : G → ℝ) :
    (pddoOperator gsys.toPDDOSystem i cert b f : ℂ) =
      ∑ q : Fin m, (b q : ℂ) * ∑ r : Fin m, (cert.invMatrix q r : ℂ) *
        idftG P (fun k =>
          star (dftG P (fun ξ => (momentKernel gsys r ξ : ℂ)) k) *
            dftG P (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [pddoOperator_eq_moment_form]
  simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul, fftG_momentVector_eq P]

/-- Real-valued FFT-PDDO derivative operator on a DFT pairing `G`. -/
noncomputable def fftPddoOperatorG (P : DFTPairing G) {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : G → ℝ) : ℝ :=
  (∑ q : Fin m, (b q : ℂ) * ∑ r : Fin m, (cert.invMatrix q r : ℂ) *
    idftG P (fun k =>
      star (dftG P (fun ξ => (momentKernel gsys r ξ : ℂ)) k) *
        dftG P (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i).re

theorem fftPddoOperatorG_eq_direct (P : DFTPairing G) {m : ℕ}
    (gsys : GridPDDOSystem G m) (i : G)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : G → ℝ) :
    fftPddoOperatorG P gsys i cert b f = pddoOperator gsys.toPDDOSystem i cert b f := by
  unfold fftPddoOperatorG
  rw [← fftG_pddo_exact_equivalence P gsys i cert b f]
  exact Complex.ofReal_re _

end Generic

/-! ## Concrete pairings: 1D `ZMod n` and tensor products -/

/-- The 1D Fourier pairing `ker x k = e^{2πi x k / n}` on `ZMod n`. -/
noncomputable def zmodPairing (n : ℕ) [NeZero n] : DFTPairing (ZMod n) where
  ker x k := dftKernel n (x * k)
  ker_add_left a b k := by rw [add_mul, dftKernel_add]
  ker_zero_left k := by rw [zero_mul, dftKernel_zero]
  ker_symm a b := by rw [mul_comm]
  star_ker a k := by rw [dftKernel_star, neg_mul]
  sum_ker_of_ne t ht := by simp [sum_dftKernel_mul, ht]

/-- The abstract DFT on `zmodPairing n` is the 1D DFT of `FFT.lean`. -/
theorem zmodPairing_dftG (n : ℕ) [NeZero n] : dftG (zmodPairing n) = dft n := by
  funext f k
  unfold dftG dft
  refine Finset.sum_congr rfl fun j _ => ?_
  show f j * dftKernel n (-j * k) = f j * dftKernel n (-(j * k))
  rw [neg_mul]

/-- The abstract IDFT on `zmodPairing n` is the 1D IDFT of `FFT.lean`. -/
theorem zmodPairing_idftG (n : ℕ) [NeZero n] : idftG (zmodPairing n) = idft n := by
  funext F j
  unfold idftG idft
  rw [ZMod.card]
  rfl

/-- Tensor product of two DFT pairings: `ker (a, b) (k, l) = ker_G a k · ker_H b l`. -/
def prodPairing {G H : Type*} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
    (P : DFTPairing G) (Q : DFTPairing H) : DFTPairing (G × H) where
  ker x k := P.ker x.1 k.1 * Q.ker x.2 k.2
  ker_add_left a b k := by
    simp only [Prod.fst_add, Prod.snd_add, P.ker_add_left, Q.ker_add_left]
    ring
  ker_zero_left k := by
    simp only [Prod.fst_zero, Prod.snd_zero, P.ker_zero_left, Q.ker_zero_left, mul_one]
  ker_symm a b := by
    rw [P.ker_symm, Q.ker_symm]
  star_ker a k := by
    simp only [star_mul', P.star_ker, Q.star_ker, Prod.fst_neg, Prod.snd_neg]
  sum_ker_of_ne t ht := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    by_cases h1 : t.1 = 0
    · have h2 : t.2 ≠ 0 := fun h2 => ht (Prod.ext h1 h2)
      rw [Q.sum_ker_of_ne _ h2, mul_zero]
    · rw [P.sum_ker_of_ne _ h1, zero_mul]

section Product

variable {G H : Type*} [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]

@[simp]
theorem prodPairing_ker (P : DFTPairing G) (Q : DFTPairing H) (x k : G × H) :
    (prodPairing P Q).ker x k = P.ker x.1 k.1 * Q.ker x.2 k.2 := rfl

/-- **Row-column separability of the tensor-product DFT**:
`ℱ_{G×H} f (k, l) = ℱ_G (a ↦ ℱ_H (b ↦ f (a, b)) l) k`. -/
theorem prodPairing_dftG (P : DFTPairing G) (Q : DFTPairing H) (f : G × H → ℂ) (k : G × H) :
    dftG (prodPairing P Q) f k = dftG P (fun a => dftG Q (fun b => f (a, b)) k.2) k.1 := by
  unfold dftG
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [prodPairing_ker, Prod.fst_neg, Prod.snd_neg]
  ring

/-- **Row-column separability of the tensor-product inverse DFT**. -/
theorem prodPairing_idftG (P : DFTPairing G) (Q : DFTPairing H) (F : G × H → ℂ) (j : G × H) :
    idftG (prodPairing P Q) F j = idftG P (fun a => idftG Q (fun b => F (a, b)) j.2) j.1 := by
  unfold idftG
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul, prodPairing_ker]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end Product

/-! ## 2D tensor-product grids `ZMod nx × ZMod ny` -/

section TwoD

variable {nx ny : ℕ} [NeZero nx] [NeZero ny]

/-- The 2D Fourier pairing on `ZMod nx × ZMod ny`. -/
noncomputable abbrev grid2Pairing (nx ny : ℕ) [NeZero nx] [NeZero ny] :
    DFTPairing (ZMod nx × ZMod ny) :=
  prodPairing (zmodPairing nx) (zmodPairing ny)

/-- 2D tensor-product DFT, computed as 1D DFTs along `y` followed by 1D DFTs along `x`. -/
noncomputable def dft2 (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (f : ZMod nx × ZMod ny → ℂ) (k : ZMod nx × ZMod ny) : ℂ :=
  dft nx (fun a => dft ny (fun b => f (a, b)) k.2) k.1

/-- 2D tensor-product IDFT, computed as iterated 1D IDFTs. -/
noncomputable def idft2 (nx ny : ℕ) [NeZero nx] [NeZero ny]
    (F : ZMod nx × ZMod ny → ℂ) (j : ZMod nx × ZMod ny) : ℂ :=
  idft nx (fun a => idft ny (fun b => F (a, b)) j.2) j.1

/-- Explicit 2D kernel form: `(ℱ₂ f)(k) = ∑_j f(j) e^{-2πi j₁k₁/nx} e^{-2πi j₂k₂/ny}`. -/
theorem dft2_eq_sum (f : ZMod nx × ZMod ny → ℂ) (k : ZMod nx × ZMod ny) :
    dft2 nx ny f k =
      ∑ j : ZMod nx × ZMod ny,
        f j * (dftKernel nx (-(j.1 * k.1)) * dftKernel ny (-(j.2 * k.2))) := by
  unfold dft2 dft
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem dft2_eq_dftG : dft2 nx ny = dftG (grid2Pairing nx ny) := by
  funext f k
  rw [prodPairing_dftG, zmodPairing_dftG, zmodPairing_dftG]
  rfl

theorem idft2_eq_idftG : idft2 nx ny = idftG (grid2Pairing nx ny) := by
  funext F j
  rw [prodPairing_idftG, zmodPairing_idftG, zmodPairing_idftG]
  rfl

/-- **2D DFT Inversion**. -/
theorem idft2_dft2 (f : ZMod nx × ZMod ny → ℂ) (j : ZMod nx × ZMod ny) :
    idft2 nx ny (dft2 nx ny f) j = f j := by
  rw [dft2_eq_dftG, idft2_eq_idftG, idftG_dftG]

/-- **2D Inverse DFT Inversion**. -/
theorem dft2_idft2 (F : ZMod nx × ZMod ny → ℂ) (k : ZMod nx × ZMod ny) :
    dft2 nx ny (idft2 nx ny F) k = F k := by
  rw [dft2_eq_dftG, idft2_eq_idftG, dftG_idftG]

/-- **2D Row-Column Commutativity**: transforming `x` then `y` equals transforming `y` then `x`. -/
theorem dft2_swap_order (f : ZMod nx × ZMod ny → ℂ) (k : ZMod nx × ZMod ny) :
    dft2 nx ny f k = dft ny (fun b => dft nx (fun a => f (a, b)) k.1) k.2 := by
  rw [dft2_eq_sum]
  unfold dft
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **2D Circular Convolution Theorem**. -/
theorem dft2_convG (K g : ZMod nx × ZMod ny → ℂ) (k : ZMod nx × ZMod ny) :
    dft2 nx ny (convG K g) k = dft2 nx ny K k * dft2 nx ny g k := by
  rw [dft2_eq_dftG, dftG_convG]

/-- **Exact 2D FFT Formula for the PDDO Moment Vector**. -/
theorem fft2_momentVector_eq {m : ℕ}
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny) m) (f : ZMod nx × ZMod ny → ℝ)
    (i : ZMod nx × ZMod ny) (q : Fin m) :
    (momentVector gsys.toPDDOSystem f i q : ℂ) =
      idft2 nx ny (fun k =>
        star (dft2 nx ny (fun ξ => (momentKernel gsys q ξ : ℂ)) k) *
          dft2 nx ny (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [dft2_eq_dftG, idft2_eq_idftG]
  exact fftG_momentVector_eq _ gsys f i q

/-- **Exact 2D FFT Formula for the PDDO Shape Matrix**. -/
theorem fft2_shapeMatrix_eq {m : ℕ}
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny) m) (i : ZMod nx × ZMod ny) (q r : Fin m) :
    (shapeMatrix gsys.toPDDOSystem i q r : ℂ) =
      idft2 nx ny (fun k =>
        star (dft2 nx ny (fun ξ => (shapeKernel gsys q r ξ : ℂ)) k) *
          dft2 nx ny (fun j => (gsys.chi j : ℂ)) k) i := by
  rw [dft2_eq_dftG, idft2_eq_idftG]
  exact fftG_shapeMatrix_eq _ gsys i q r

/-- **Exact 2D Tensor-Product FFT-PDDO Equivalence (二维张量积 FFT-PDDO 零误差等价定理)**:
on a periodic background grid `ZMod nx × ZMod ny` with arbitrary domain indicator `χ`, the
row-column FFT-evaluated PDDO derivative equals the direct-sum PDDO derivative exactly. -/
theorem fft2_pddo_exact_equivalence {m : ℕ}
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny) m) (i : ZMod nx × ZMod ny)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : ZMod nx × ZMod ny → ℝ) :
    (pddoOperator gsys.toPDDOSystem i cert b f : ℂ) =
      ∑ q : Fin m, (b q : ℂ) * ∑ r : Fin m, (cert.invMatrix q r : ℂ) *
        idft2 nx ny (fun k =>
          star (dft2 nx ny (fun ξ => (momentKernel gsys r ξ : ℂ)) k) *
            dft2 nx ny (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [dft2_eq_dftG, idft2_eq_idftG]
  exact fftG_pddo_exact_equivalence _ gsys i cert b f

end TwoD

/-! ## 3D tensor-product grids `ZMod nx × ZMod ny × ZMod nz` -/

section ThreeD

variable {nx ny nz : ℕ} [NeZero nx] [NeZero ny] [NeZero nz]

/-- The 3D Fourier pairing on `ZMod nx × ZMod ny × ZMod nz`. -/
noncomputable abbrev grid3Pairing (nx ny nz : ℕ) [NeZero nx] [NeZero ny] [NeZero nz] :
    DFTPairing (ZMod nx × ZMod ny × ZMod nz) :=
  prodPairing (zmodPairing nx) (prodPairing (zmodPairing ny) (zmodPairing nz))

/-- 3D tensor-product DFT, computed as 1D DFTs along `z`, then `y`, then `x`. -/
noncomputable def dft3 (nx ny nz : ℕ) [NeZero nx] [NeZero ny] [NeZero nz]
    (f : ZMod nx × ZMod ny × ZMod nz → ℂ) (k : ZMod nx × ZMod ny × ZMod nz) : ℂ :=
  dft nx (fun a => dft ny (fun b => dft nz (fun c => f (a, b, c)) k.2.2) k.2.1) k.1

/-- 3D tensor-product IDFT, computed as iterated 1D IDFTs. -/
noncomputable def idft3 (nx ny nz : ℕ) [NeZero nx] [NeZero ny] [NeZero nz]
    (F : ZMod nx × ZMod ny × ZMod nz → ℂ) (j : ZMod nx × ZMod ny × ZMod nz) : ℂ :=
  idft nx (fun a => idft ny (fun b => idft nz (fun c => F (a, b, c)) j.2.2) j.2.1) j.1

/-- Explicit 3D kernel form of `dft3`. -/
theorem dft3_eq_sum (f : ZMod nx × ZMod ny × ZMod nz → ℂ) (k : ZMod nx × ZMod ny × ZMod nz) :
    dft3 nx ny nz f k =
      ∑ j : ZMod nx × ZMod ny × ZMod nz,
        f j * (dftKernel nx (-(j.1 * k.1)) *
          (dftKernel ny (-(j.2.1 * k.2.1)) * dftKernel nz (-(j.2.2 * k.2.2)))) := by
  unfold dft3 dft
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem dft3_eq_dftG : dft3 nx ny nz = dftG (grid3Pairing nx ny nz) := by
  funext f k
  simp only [grid3Pairing, prodPairing_dftG, zmodPairing_dftG]
  rfl

theorem idft3_eq_idftG : idft3 nx ny nz = idftG (grid3Pairing nx ny nz) := by
  funext F j
  simp only [grid3Pairing, prodPairing_idftG, zmodPairing_idftG]
  rfl

/-- **3D DFT Inversion**. -/
theorem idft3_dft3 (f : ZMod nx × ZMod ny × ZMod nz → ℂ) (j : ZMod nx × ZMod ny × ZMod nz) :
    idft3 nx ny nz (dft3 nx ny nz f) j = f j := by
  rw [dft3_eq_dftG, idft3_eq_idftG, idftG_dftG]

/-- **3D Inverse DFT Inversion**. -/
theorem dft3_idft3 (F : ZMod nx × ZMod ny × ZMod nz → ℂ) (k : ZMod nx × ZMod ny × ZMod nz) :
    dft3 nx ny nz (idft3 nx ny nz F) k = F k := by
  rw [dft3_eq_dftG, idft3_eq_idftG, dftG_idftG]

/-- **3D Circular Convolution Theorem**. -/
theorem dft3_convG (K g : ZMod nx × ZMod ny × ZMod nz → ℂ) (k : ZMod nx × ZMod ny × ZMod nz) :
    dft3 nx ny nz (convG K g) k = dft3 nx ny nz K k * dft3 nx ny nz g k := by
  rw [dft3_eq_dftG, dftG_convG]

/-- **Exact 3D FFT Formula for the PDDO Moment Vector**. -/
theorem fft3_momentVector_eq {m : ℕ}
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny × ZMod nz) m)
    (f : ZMod nx × ZMod ny × ZMod nz → ℝ) (i : ZMod nx × ZMod ny × ZMod nz) (q : Fin m) :
    (momentVector gsys.toPDDOSystem f i q : ℂ) =
      idft3 nx ny nz (fun k =>
        star (dft3 nx ny nz (fun ξ => (momentKernel gsys q ξ : ℂ)) k) *
          dft3 nx ny nz (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [dft3_eq_dftG, idft3_eq_idftG]
  exact fftG_momentVector_eq _ gsys f i q

/-- **Exact 3D FFT Formula for the PDDO Shape Matrix**. -/
theorem fft3_shapeMatrix_eq {m : ℕ}
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny × ZMod nz) m)
    (i : ZMod nx × ZMod ny × ZMod nz) (q r : Fin m) :
    (shapeMatrix gsys.toPDDOSystem i q r : ℂ) =
      idft3 nx ny nz (fun k =>
        star (dft3 nx ny nz (fun ξ => (shapeKernel gsys q r ξ : ℂ)) k) *
          dft3 nx ny nz (fun j => (gsys.chi j : ℂ)) k) i := by
  rw [dft3_eq_dftG, idft3_eq_idftG]
  exact fftG_shapeMatrix_eq _ gsys i q r

/-- **Exact 3D Tensor-Product FFT-PDDO Equivalence (三维张量积 FFT-PDDO 零误差等价定理)**. -/
theorem fft3_pddo_exact_equivalence {m : ℕ}
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny × ZMod nz) m)
    (i : ZMod nx × ZMod ny × ZMod nz)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : ZMod nx × ZMod ny × ZMod nz → ℝ) :
    (pddoOperator gsys.toPDDOSystem i cert b f : ℂ) =
      ∑ q : Fin m, (b q : ℂ) * ∑ r : Fin m, (cert.invMatrix q r : ℂ) *
        idft3 nx ny nz (fun k =>
          star (dft3 nx ny nz (fun ξ => (momentKernel gsys r ξ : ℂ)) k) *
            dft3 nx ny nz (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [dft3_eq_dftG, idft3_eq_idftG]
  exact fftG_pddo_exact_equivalence _ gsys i cert b f

end ThreeD

/-! ## Multivariate monomial bases: multi-index kernel reduction -/

/-- Multivariate monomial kernel `K_s(ξ) = (∏_l (coord_l ξ)^{s_l}) w(ξ)`. -/
def multiMonomialKernel {G : Type*} {d : ℕ} (coord : Fin d → G → ℝ) (w : G → ℝ)
    (s : Fin d → ℕ) : G → ℝ :=
  fun ξ => (∏ l : Fin d, coord l ξ ^ s l) * w ξ

/-- **Multi-index kernel reduction**: for a multivariate monomial basis
`P_q(ξ) = ∏_l (coord_l ξ)^{α_q(l)}`, the shape-matrix kernel depends only on `α_q + α_r`,
so the number of distinct FFT kernels is the number of distinct multi-index sums. -/
theorem multiMonomial_shapeKernel_eq_add {G : Type*} [Fintype G] [AddCommGroup G] {m d : ℕ}
    (gsys : GridPDDOSystem G m) (coord : Fin d → G → ℝ) (α : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : G, gsys.basis q ξ = ∏ l : Fin d, coord l ξ ^ α q l)
    (q r : Fin m) :
    shapeKernel gsys q r = multiMonomialKernel coord gsys.kernelWeight (α q + α r) := by
  funext ξ
  unfold shapeKernel multiMonomialKernel
  rw [hbasis q ξ, hbasis r ξ, ← Finset.prod_mul_distrib]
  simp only [Pi.add_apply, pow_add]

theorem multiMonomial_shapeMatrix_eq_conv {G : Type*} [Fintype G] [AddCommGroup G] {m d : ℕ}
    (gsys : GridPDDOSystem G m) (coord : Fin d → G → ℝ) (α : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : G, gsys.basis q ξ = ∏ l : Fin d, coord l ξ ^ α q l)
    (i : G) (q r : Fin m) :
    shapeMatrix gsys.toPDDOSystem i q r =
      discreteConv (reflect (multiMonomialKernel coord gsys.kernelWeight (α q + α r)))
        gsys.chi i := by
  rw [grid_shapeMatrix_eq_conv, multiMonomial_shapeKernel_eq_add gsys coord α hbasis q r]

/-! ## Linear PDE equivalence on any DFT pairing (covers 2D/3D grids) -/

section PDE

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Linear PDE spatial operator `L u(x_i) = ∑_k coeff k i * D^{target k} u(x_i)` on a grid `G`. -/
structure GridLinearPDEOperator (G : Type*) (m K : ℕ) where
  coeff : Fin K → G → ℝ
  target : Fin K → Fin m → ℝ

/-- Evaluate a linear PDE operator using direct-sum PDDO. -/
def GridLinearPDEOperator.evalDirect {m K : ℕ}
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : G → ℝ) (i : G) : ℝ :=
  ∑ k : Fin K, op.coeff k i * pddoOperator gsys.toPDDOSystem i (certs i) (op.target k) u

/-- Evaluate a linear PDE operator using FFT-PDDO with DFT pairing `P`. -/
noncomputable def GridLinearPDEOperator.evalFFT {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : G → ℝ) (i : G) : ℝ :=
  ∑ k : Fin K, op.coeff k i * fftPddoOperatorG P gsys i (certs i) (op.target k) u

/-- **Linear PDE Operator Equivalence on `G`** (2D/3D grids via `grid2Pairing`/`grid3Pairing`). -/
theorem gridLinearPDE_fft_eq_direct {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i) (u : G → ℝ) (i : G) :
    op.evalFFT P gsys certs u i = op.evalDirect gsys certs u i := by
  unfold GridLinearPDEOperator.evalFFT GridLinearPDEOperator.evalDirect
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fftPddoOperatorG_eq_direct]

/-- Stationary BVP on `G`: `L u = rhs` on interior nodes, `B u = bcRhs` on boundary nodes. -/
structure GridStationaryBVP (G : Type*) (m K_int K_bc : ℕ) where
  interiorOp : GridLinearPDEOperator G m K_int
  boundaryOp : GridLinearPDEOperator G m K_bc
  isInterior : G → Prop
  isBoundary : G → Prop
  rhs : G → ℝ
  bcRhs : G → ℝ

def GridStationaryBVP.SolvesDirect {m K_int K_bc : ℕ}
    (bvp : GridStationaryBVP G m K_int K_bc) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i) (u : G → ℝ) : Prop :=
  (∀ i, bvp.isInterior i → bvp.interiorOp.evalDirect gsys certs u i = bvp.rhs i) ∧
  (∀ i, bvp.isBoundary i → bvp.boundaryOp.evalDirect gsys certs u i = bvp.bcRhs i)

def GridStationaryBVP.SolvesFFT {m K_int K_bc : ℕ} (P : DFTPairing G)
    (bvp : GridStationaryBVP G m K_int K_bc) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i) (u : G → ℝ) : Prop :=
  (∀ i, bvp.isInterior i → bvp.interiorOp.evalFFT P gsys certs u i = bvp.rhs i) ∧
  (∀ i, bvp.isBoundary i → bvp.boundaryOp.evalFFT P gsys certs u i = bvp.bcRhs i)

/-- **Stationary BVP Solution Equivalence on `G`**. -/
theorem gridStationaryPDE_fft_iff_direct {m K_int K_bc : ℕ} (P : DFTPairing G)
    (bvp : GridStationaryBVP G m K_int K_bc) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i) (u : G → ℝ) :
    bvp.SolvesFFT P gsys certs u ↔ bvp.SolvesDirect gsys certs u := by
  unfold GridStationaryBVP.SolvesFFT GridStationaryBVP.SolvesDirect
  simp only [gridLinearPDE_fft_eq_direct]

/-- Explicit forward Euler trajectory on `G` under direct PDDO. -/
def gridExplicitEulerTrajDirect {m K : ℕ}
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → G → ℝ) (u0 : G → ℝ) : ℕ → G → ℝ
  | 0 => u0
  | t + 1 => fun i =>
      let ut := gridExplicitEulerTrajDirect op gsys certs dt src u0 t
      ut i + dt * (op.evalDirect gsys certs ut i + src t i)

/-- Explicit forward Euler trajectory on `G` under FFT-PDDO. -/
noncomputable def gridExplicitEulerTrajFFT {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → G → ℝ) (u0 : G → ℝ) : ℕ → G → ℝ
  | 0 => u0
  | t + 1 => fun i =>
      let ut := gridExplicitEulerTrajFFT P op gsys certs dt src u0 t
      ut i + dt * (op.evalFFT P gsys certs ut i + src t i)

/-- **Explicit Euler Trajectory Equivalence on `G`** at every time step. -/
theorem gridExplicitEulerTraj_fft_eq_direct {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → G → ℝ) (u0 : G → ℝ) (t : ℕ) :
    gridExplicitEulerTrajFFT P op gsys certs dt src u0 t =
      gridExplicitEulerTrajDirect op gsys certs dt src u0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext i
      simp only [gridExplicitEulerTrajFFT, gridExplicitEulerTrajDirect, ih,
        gridLinearPDE_fft_eq_direct]

/-- Explicit 2-step central-difference trajectory on `G` under direct PDDO. -/
def gridCentralDiffTrajDirect {m K : ℕ}
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → G → ℝ) (u0 u1 : G → ℝ) : ℕ → G → ℝ
  | 0 => u0
  | 1 => u1
  | t + 2 => fun i =>
      let uPrev := gridCentralDiffTrajDirect op gsys certs dt src u0 u1 t
      let uCurr := gridCentralDiffTrajDirect op gsys certs dt src u0 u1 (t + 1)
      2 * uCurr i - uPrev i + dt ^ 2 * (op.evalDirect gsys certs uCurr i + src (t + 1) i)

/-- Explicit 2-step central-difference trajectory on `G` under FFT-PDDO. -/
noncomputable def gridCentralDiffTrajFFT {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → G → ℝ) (u0 u1 : G → ℝ) : ℕ → G → ℝ
  | 0 => u0
  | 1 => u1
  | t + 2 => fun i =>
      let uPrev := gridCentralDiffTrajFFT P op gsys certs dt src u0 u1 t
      let uCurr := gridCentralDiffTrajFFT P op gsys certs dt src u0 u1 (t + 1)
      2 * uCurr i - uPrev i + dt ^ 2 * (op.evalFFT P gsys certs uCurr i + src (t + 1) i)

/-- **Central-Difference Trajectory Equivalence on `G`** at every time step. -/
theorem gridCentralDiffTraj_fft_eq_direct {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (dt : ℝ) (src : ℕ → G → ℝ) (u0 u1 : G → ℝ) (t : ℕ) :
    gridCentralDiffTrajFFT P op gsys certs dt src u0 u1 t =
      gridCentralDiffTrajDirect op gsys certs dt src u0 u1 t := by
  have hpair : ∀ k : ℕ,
      gridCentralDiffTrajFFT P op gsys certs dt src u0 u1 k =
        gridCentralDiffTrajDirect op gsys certs dt src u0 u1 k ∧
      gridCentralDiffTrajFFT P op gsys certs dt src u0 u1 (k + 1) =
        gridCentralDiffTrajDirect op gsys certs dt src u0 u1 (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        funext i
        simp only [gridCentralDiffTrajFFT, gridCentralDiffTrajDirect, ih.1, ih.2,
          gridLinearPDE_fft_eq_direct]
  exact (hpair t).1

/-- Implicit θ-method step equation on `G` under direct PDDO. -/
def GridSatisfiesThetaStepDirect {m K : ℕ}
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt : ℝ) (src u_curr u_next : G → ℝ) : Prop :=
  ∀ i : G,
    u_next i - theta * dt * op.evalDirect gsys certs u_next i =
      u_curr i + (1 - theta) * dt * op.evalDirect gsys certs u_curr i + dt * src i

/-- Implicit θ-method step equation on `G` under FFT-PDDO. -/
def GridSatisfiesThetaStepFFT {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt : ℝ) (src u_curr u_next : G → ℝ) : Prop :=
  ∀ i : G,
    u_next i - theta * dt * op.evalFFT P gsys certs u_next i =
      u_curr i + (1 - theta) * dt * op.evalFFT P gsys certs u_curr i + dt * src i

/-- **Implicit θ-Method Equivalence on `G`**. -/
theorem gridThetaStep_fft_iff_direct {m K : ℕ} (P : DFTPairing G)
    (op : GridLinearPDEOperator G m K) (gsys : GridPDDOSystem G m)
    (certs : ∀ i : G, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (theta dt : ℝ) (src u_curr u_next : G → ℝ) :
    GridSatisfiesThetaStepFFT P op gsys certs theta dt src u_curr u_next ↔
      GridSatisfiesThetaStepDirect op gsys certs theta dt src u_curr u_next := by
  unfold GridSatisfiesThetaStepFFT GridSatisfiesThetaStepDirect
  simp only [gridLinearPDE_fft_eq_direct]

end PDE

/-- **2D Linear PDE Operator Equivalence** with row-column FFT on `ZMod nx × ZMod ny`. -/
theorem linearPDE2_fft_eq_direct {nx ny m K : ℕ} [NeZero nx] [NeZero ny]
    (op : GridLinearPDEOperator (ZMod nx × ZMod ny) m K)
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny) m)
    (certs : ∀ i, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod nx × ZMod ny → ℝ) (i : ZMod nx × ZMod ny) :
    op.evalFFT (grid2Pairing nx ny) gsys certs u i = op.evalDirect gsys certs u i :=
  gridLinearPDE_fft_eq_direct _ op gsys certs u i

/-- **3D Linear PDE Operator Equivalence** with tensor-product FFT on
`ZMod nx × ZMod ny × ZMod nz`. -/
theorem linearPDE3_fft_eq_direct {nx ny nz m K : ℕ} [NeZero nx] [NeZero ny] [NeZero nz]
    (op : GridLinearPDEOperator (ZMod nx × ZMod ny × ZMod nz) m K)
    (gsys : GridPDDOSystem (ZMod nx × ZMod ny × ZMod nz) m)
    (certs : ∀ i, ShapeMatrixCertificate gsys.toPDDOSystem i)
    (u : ZMod nx × ZMod ny × ZMod nz → ℝ) (i : ZMod nx × ZMod ny × ZMod nz) :
    op.evalFFT (grid3Pairing nx ny nz) gsys certs u i = op.evalDirect gsys certs u i :=
  gridLinearPDE_fft_eq_direct _ op gsys certs u i

end FFTPDDO
end PeriLean
