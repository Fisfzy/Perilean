import PeriLean.FFTPDDO.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Discrete Fourier Transform & Exact FFT-PDDO Equivalence (离散傅里叶变换与 FFT-PDDO 精确等价)

This module formalizes the 1D Discrete Fourier Transform (DFT) on `ZMod n` (`n > 0`)
and proves:
1. DFT / IDFT inversion theorems (`idft_dft`, `dft_idft`).
2. Circular convolution theorem (`dft_convC`, `convC_eq_idft_mul`).
3. Reflection-conjugation identity for real kernels (`dft_reflect_real`).
4. Exact FFT evaluation of the PDDO moment vector `m_i` and shape matrix `A_i`
   on a uniform periodic background grid with domain indicator `χ`.
5. Zero-error algebraic equivalence between FFT-PDDO and direct-sum PDDO
   (`fft_pddo_exact_equivalence`).
-/

/-- Complex circular convolution on `ZMod n`. -/
def discreteConvC {n : ℕ} [NeZero n] (K g : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  ∑ j : ZMod n, K (i - j) * g j

/-- Fourier character `e^{2πi · t / n}` on `ZMod n`. -/
noncomputable def dftKernel (n : ℕ) (t : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (n : ℂ))

/-- Helper: `exp(2πi * m / n)` depends only on `m mod n`. -/
private theorem exp_two_pi_I_nat_div_mod {n : ℕ} [NeZero n] (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : (m : ℂ) = (n : ℂ) * ((m / n : ℕ) : ℂ) + ((m % n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m n).symm
  have hexp :
      2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * ((m % n : ℕ) : ℂ) / (n : ℂ) +
          ((m / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hn]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem dftKernel_zero (n : ℕ) [NeZero n] : dftKernel n 0 = 1 := by
  unfold dftKernel
  simp

theorem dftKernel_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    dftKernel n (a + b) = dftKernel n a * dftKernel n b := by
  unfold dftKernel
  rw [ZMod.val_add, exp_two_pi_I_nat_div_mod, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dftKernel_neg {n : ℕ} [NeZero n] (a : ZMod n) :
    dftKernel n (-a) = (dftKernel n a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← dftKernel_add, neg_add_cancel, dftKernel_zero]

theorem dftKernel_star {n : ℕ} [NeZero n] (a : ZMod n) :
    star (dftKernel n a) = dftKernel n (-a) := by
  rw [dftKernel_neg]
  unfold dftKernel
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  have ha : (starRingEnd ℂ) (a.val : ℂ) = (a.val : ℂ) := map_natCast (starRingEnd ℂ) a.val
  have hn : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := map_natCast (starRingEnd ℂ) n
  rw [map_div₀, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ha, hn]
  ring

theorem dftKernel_ne_one {n : ℕ} [NeZero n] {t : ZMod n} (ht : t ≠ 0) :
    dftKernel n t ≠ 1 := by
  unfold dftKernel
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval : (t.val : ℂ) = (k : ℂ) * (n : ℂ) := by
    have hmul : (2 * Real.pi * Complex.I : ℂ) * (t.val : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) * (n : ℂ)) := by
      have h1 : 2 * Real.pi * Complex.I * (t.val : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
        exact (div_eq_iff hn_ne).mp hk
      linear_combination h1
    exact mul_left_cancel₀ hpi hmul
  have hreal : (t.val : ℝ) = (k : ℝ) * (n : ℝ) := by
    exact_mod_cast hval
  have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (by
    intro h0
    apply ht
    have hcast : ((t.val : ℕ) : ZMod n) = (0 : ZMod n) := by simp [h0]
    simpa [ZMod.natCast_zmod_val] using hcast)
  have ht_lt : t.val < n := ZMod.val_lt t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by
      rw [← hreal]
      exact Nat.cast_pos.mpr ht_pos
    exact pos_of_mul_pos_left this hn_pos.le
  have hk_lt_one : (k : ℝ) < 1 := by
    have : (k : ℝ) * (n : ℝ) < 1 * (n : ℝ) := by
      rw [← hreal, one_mul]
      exact Nat.cast_lt.mpr ht_lt
    exact lt_of_mul_lt_mul_right this hn_pos.le
  have hk_int_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
  have hk_int_lt : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hk_lt_one)
  omega

/-- Root-of-unity orthogonality on `ZMod n`:
`∑ k : ZMod n, e^{2πi (t·k)/n} = n` if `t = 0`, else `0`. -/
theorem sum_dftKernel_mul {n : ℕ} [NeZero n] (t : ZMod n) :
    ∑ k : ZMod n, dftKernel n (t * k) = if t = 0 then (n : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [dftKernel_zero, ZMod.card]
  · simp only [ht, ↓reduceIte]
    set S : ℂ := ∑ k : ZMod n, dftKernel n (t * k)
    have hshift : dftKernel n t * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      calc
        ∑ k : ZMod n, dftKernel n t * dftKernel n (t * k)
            = ∑ k : ZMod n, dftKernel n (t * (k + 1)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← dftKernel_add]
              congr 1
              ring
        _ = ∑ k : ZMod n, dftKernel n (t * k) := by
              exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
    have hzero : (dftKernel n t - 1) * S = 0 := by
      linear_combination hshift
    have hne : dftKernel n t - 1 ≠ 0 := sub_ne_zero.mpr (dftKernel_ne_one ht)
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- 1D Discrete Fourier Transform (DFT):
`(ℱ f)(k) = ∑_j f(j) e^{-2πi j k / n}`. -/
noncomputable def dft (n : ℕ) [NeZero n] (f : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  ∑ j : ZMod n, f j * dftKernel n (-(j * k))

/-- 1D Inverse Discrete Fourier Transform (IDFT):
`(ℱ⁻¹ F)(j) = (1/n) ∑_k F(k) e^{2πi j k / n}`. -/
noncomputable def idft (n : ℕ) [NeZero n] (F : ZMod n → ℂ) (j : ZMod n) : ℂ :=
  ((n : ℂ)⁻¹) * ∑ k : ZMod n, F k * dftKernel n (j * k)

/-- **DFT Inversion Theorem**: `idft n (dft n f) = f`. -/
theorem idft_dft {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (j : ZMod n) :
    idft n (dft n f) j = f j := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold idft dft
  calc
    (n : ℂ)⁻¹ * ∑ k : ZMod n, (∑ l : ZMod n, f l * dftKernel n (-(l * k))) * dftKernel n (j * k)
        = (n : ℂ)⁻¹ * ∑ k : ZMod n, ∑ l : ZMod n, f l * dftKernel n ((j - l) * k) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_assoc, ← dftKernel_add]
          congr 2
          ring
    _ = (n : ℂ)⁻¹ * ∑ l : ZMod n, ∑ k : ZMod n, f l * dftKernel n ((j - l) * k) := by
          rw [Finset.sum_comm]
    _ = (n : ℂ)⁻¹ * ∑ l : ZMod n, f l * ∑ k : ZMod n, dftKernel n ((j - l) * k) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
    _ = (n : ℂ)⁻¹ * ∑ l : ZMod n, f l * (if j - l = 0 then (n : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [sum_dftKernel_mul]
    _ = (n : ℂ)⁻¹ * (f j * (n : ℂ)) := by
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj
            have hne : j - l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlj)
            simp [hne]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
    _ = f j := by field_simp [hn]

/-- **Circular Convolution Theorem (圆周卷积定理)**:
`ℱ(K * g)(k) = ℱ(K)(k) · ℱ(g)(k)`. -/
theorem dft_convC {n : ℕ} [NeZero n] (K g : ZMod n → ℂ) (k : ZMod n) :
    dft n (discreteConvC K g) k = dft n K k * dft n g k := by
  unfold dft discreteConvC
  calc
    ∑ i : ZMod n, (∑ j : ZMod n, K (i - j) * g j) * dftKernel n (-(i * k))
        = ∑ i : ZMod n, ∑ j : ZMod n,
            (K (i - j) * dftKernel n (-((i - j) * k))) * (g j * dftKernel n (-(j * k))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hker : dftKernel n (-(i * k)) =
              dftKernel n (-((i - j) * k)) * dftKernel n (-(j * k)) := by
            rw [← dftKernel_add]
            congr 1
            ring
          rw [hker]
          ring
    _ = ∑ j : ZMod n, ∑ i : ZMod n,
            (K (i - j) * dftKernel n (-((i - j) * k))) * (g j * dftKernel n (-(j * k))) :=
          Finset.sum_comm
    _ = ∑ j : ZMod n, (∑ s : ZMod n, K s * dftKernel n (-(s * k))) *
            (g j * dftKernel n (-(j * k))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsub : ∑ i : ZMod n, K (i - j) * dftKernel n (-((i - j) * k)) =
              ∑ s : ZMod n, K s * dftKernel n (-(s * k)) :=
            Fintype.sum_equiv (Equiv.subRight j)
              (fun i => K (i - j) * dftKernel n (-((i - j) * k)))
              (fun s => K s * dftKernel n (-(s * k)))
              fun _ => rfl
          rw [← Finset.sum_mul, hsub]
    _ = (∑ s : ZMod n, K s * dftKernel n (-(s * k))) *
          (∑ j : ZMod n, g j * dftKernel n (-(j * k))) := by
          rw [← Finset.mul_sum]

/-- Circular convolution recovered by pointwise spectral multiplication and IDFT. -/
theorem convC_eq_idft_mul {n : ℕ} [NeZero n] (K g : ZMod n → ℂ) (i : ZMod n) :
    discreteConvC K g i = idft n (fun k => dft n K k * dft n g k) i := by
  have h := (idft_dft (discreteConvC K g) i).symm
  rw [h]
  congr 1
  funext k
  exact dft_convC K g k

/-- For a real kernel `K`, the DFT of its reflection `K^~(ξ) = K(-ξ)` is the complex
conjugate of the DFT of `K`. -/
theorem dft_reflect_real {n : ℕ} [NeZero n] (K : ZMod n → ℝ) (k : ZMod n) :
    dft n (fun ξ => (reflect K ξ : ℂ)) k = star (dft n (fun ξ => (K ξ : ℂ)) k) := by
  unfold dft reflect
  rw [star_sum]
  calc
    ∑ j : ZMod n, (K (-j) : ℂ) * dftKernel n (-(j * k))
        = ∑ s : ZMod n, (K s : ℂ) * dftKernel n (s * k) := by
          refine Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun j => ?_
          simp only [Equiv.neg_apply]
          congr 2
          ring
    _ = ∑ s : ZMod n, star ((K s : ℂ) * dftKernel n (-(s * k))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [star_mul', dftKernel_star, neg_neg]
          simp

/-- Helper: real discrete convolution lifts to complex discrete convolution. -/
theorem ofReal_discreteConv {n : ℕ} [NeZero n] (K g : ZMod n → ℝ) (i : ZMod n) :
    (discreteConv K g i : ℂ) = discreteConvC (fun ξ => (K ξ : ℂ)) (fun j => (g j : ℂ)) i := by
  unfold discreteConv discreteConvC
  push_cast
  rfl

/-- **Exact FFT Formula for PDDO Moment Vector**:
`(m_i(q) : ℂ) = ℱ⁻¹( conj(ℱ(K_q)) · ℱ(χ · f) )(i)`. -/
theorem fft_momentVector_eq {n : ℕ} [NeZero n] {m : ℕ}
    (gsys : GridPDDOSystem (ZMod n) m) (f : ZMod n → ℝ) (i : ZMod n) (q : Fin m) :
    (momentVector gsys.toPDDOSystem f i q : ℂ) =
      idft n (fun k =>
        star (dft n (fun ξ => (momentKernel gsys q ξ : ℂ)) k) *
          dft n (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [grid_momentVector_eq_conv, ofReal_discreteConv, convC_eq_idft_mul]
  congr 1
  funext k
  rw [dft_reflect_real]

/-- **Exact FFT Formula for PDDO Shape Matrix**:
`(A_i(q, r) : ℂ) = ℱ⁻¹( conj(ℱ(K_{q,r})) · ℱ(χ) )(i)`. -/
theorem fft_shapeMatrix_eq {n : ℕ} [NeZero n] {m : ℕ}
    (gsys : GridPDDOSystem (ZMod n) m) (i : ZMod n) (q r : Fin m) :
    (shapeMatrix gsys.toPDDOSystem i q r : ℂ) =
      idft n (fun k =>
        star (dft n (fun ξ => (shapeKernel gsys q r ξ : ℂ)) k) *
          dft n (fun j => (gsys.chi j : ℂ)) k) i := by
  rw [grid_shapeMatrix_eq_conv, ofReal_discreteConv, convC_eq_idft_mul]
  congr 1
  funext k
  rw [dft_reflect_real]

/-- **Exact FFT-PDDO Equivalence Theorem (FFT-PDDO 零误差等价定理)**:
When particles coincide with a uniform periodic background grid `ZMod n` with arbitrary
truncated domain indicator `χ`, the FFT-evaluated PDDO derivative equals the direct-sum
PDDO derivative with zero approximation error. -/
theorem fft_pddo_exact_equivalence {n : ℕ} [NeZero n] {m : ℕ}
    (gsys : GridPDDOSystem (ZMod n) m) (i : ZMod n)
    (cert : ShapeMatrixCertificate gsys.toPDDOSystem i)
    (b : Fin m → ℝ) (f : ZMod n → ℝ) :
    (pddoOperator gsys.toPDDOSystem i cert b f : ℂ) =
      ∑ q : Fin m, (b q : ℂ) * ∑ r : Fin m, (cert.invMatrix q r : ℂ) *
        idft n (fun k =>
          star (dft n (fun ξ => (momentKernel gsys r ξ : ℂ)) k) *
            dft n (fun j => ((gsys.chi j * f j : ℝ) : ℂ)) k) i := by
  rw [pddoOperator_eq_moment_form]
  simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_mul, fft_momentVector_eq]

end FFTPDDO
end PeriLean
