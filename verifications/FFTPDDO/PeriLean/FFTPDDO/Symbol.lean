import PeriLean.FFTPDDO.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Fourier Symbol, Plane-Wave Eigenfunctions & Dispersion Analysis (傅里叶符号与色散分析)

This module formalizes the spectral / dispersion properties of 1D PDDO operators:
1. Plane waves `e_k(x) = exp(i k x)` are exact eigenfunctions with eigenvalue equal to the
   Fourier symbol `σ_b(k) = ∑_j g^b(ξ_{ij}) exp(i k ξ_{ij}) V_j` (`pddoOperatorC_planeWave`).
2. **Taylor / Moment Consistency (`fourierSymbol_iteratedDeriv_zero_monomial`)**:
   For the 1D monomial basis `P_q(ξ) = ξ^q`, the `r`-th derivative of `σ_b(k)` at `k = 0`
   satisfies `σ_b^{(r)}(0) = i^r b_r` for all `r < m`.
   In particular, for `b_r = p! · δ_{p,r}`, `σ_p(k)` matches `(i k)^p` through degree `m - 1`,
   formally establishing `σ_p(k) = (i k)^p + O(k^m)`.
3. Uniform spectral bound `‖σ_b(k)‖ ≤ ∑_j |g^b(ξ_{ij})| V_j` (`fourierSymbol_norm_le`).
4. Hermitian symmetry (`fourierSymbol_conj_neg`) and parity laws:
   even symmetric PD functions have purely real symbols (zero dissipation, pure dispersion),
   while odd antisymmetric PD functions have purely imaginary symbols.
-/

/-- Plane wave `e_k(x) = exp(i k x)`. -/
noncomputable def planeWave (k x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- Complexified PDDO operator acting on complex-valued fields `f : ι → ℂ`. -/
noncomputable def pddoOperatorC {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ j : ι, f j * (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ)

/-- **Fourier Symbol** of the 1D PDDO operator at particle `i`:
`σ_b(k) = ∑_j g^b(ξ_{ij}) exp(i k ξ_{ij}) V_j`. -/
noncomputable def fourierSymbol {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : ℝ) : ℂ :=
  ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
    Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j)) * (sys.vol j : ℂ)

/-- **Plane-Wave Eigenfunction Theorem (平面波特征函数定理)**:
`D^b (e^{i k x})(x_i) = σ_b(k) e^{i k x_i}`. -/
theorem pddoOperatorC_planeWave {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : ℝ) :
    pddoOperatorC sys i cert b (fun j => planeWave k (sys.pos j)) =
      fourierSymbol sys i cert b k * planeWave k (sys.pos i) := by
  unfold pddoOperatorC fourierSymbol planeWave
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpos : (sys.pos j : ℂ) = Complex.ofReal (bond sys i j) + (sys.pos i : ℂ) := by
    unfold bond
    push_cast
    ring
  have hexp :
      Complex.exp (Complex.I * (k : ℂ) * (sys.pos j : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j)) *
          Complex.exp (Complex.I * (k : ℂ) * (sys.pos i : ℂ)) := by
    rw [hpos, mul_add, Complex.exp_add]
  dsimp only
  rw [hexp]
  ring

/-! ### Iterated Derivatives of the Fourier Symbol at `k = 0` -/

private theorem hasDerivAt_planeWave_freq (ξ k : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)))
      ((Complex.I * (ξ : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ))) k := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * (Complex.I * (ξ : ℂ))) (Complex.I * (ξ : ℂ)) k := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).mul_const (Complex.I * (ξ : ℂ))
  have hexp := hlin.cexp
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * (Complex.I * (ξ : ℂ)))) := by
    funext t
    congr 1
    ring
  rw [hfun]
  have hderiv :
      Complex.exp ((k : ℂ) * (Complex.I * (ξ : ℂ))) * (Complex.I * (ξ : ℂ)) =
        Complex.I * (ξ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ)) := by
    rw [mul_comm]
    congr 2
    ring
  rw [← hderiv]
  exact hexp

private theorem iteratedDeriv_planeWave_freq (ξ : ℝ) :
    ∀ r : ℕ, ∀ k : ℝ,
      iteratedDeriv r (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) k =
        (Complex.I * (ξ : ℂ)) ^ r * Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ))
  | 0, k => by simp [iteratedDeriv_zero]
  | r + 1, k => by
      rw [iteratedDeriv_succ]
      have hfun :
          iteratedDeriv r (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) =
            fun t : ℝ => (Complex.I * (ξ : ℂ)) ^ r *
              Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) := by
        funext t
        exact iteratedDeriv_planeWave_freq ξ r t
      rw [hfun]
      have hd : HasDerivAt
          (fun t : ℝ => (Complex.I * (ξ : ℂ)) ^ r *
            Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)))
          ((Complex.I * (ξ : ℂ)) ^ r *
            ((Complex.I * (ξ : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ)))) k :=
        (hasDerivAt_planeWave_freq ξ k).const_mul ((Complex.I * (ξ : ℂ)) ^ r)
      rw [hd.deriv]
      ring

private theorem contDiff_planeWave_freq (ξ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) := by
  have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => Complex.I * (t : ℂ) * (ξ : ℂ)) :=
    (contDiff_const.mul h1).mul contDiff_const
  exact Complex.contDiff_exp.comp h2

/-- General `r`-th derivative of the Fourier symbol at `k = 0`:
`σ_b^{(r)}(0) = i^r ∑_j ξ_{ij}^r g^b(ξ_{ij}) V_j`. -/
theorem fourierSymbol_iteratedDeriv_zero {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (r : ℕ) :
    iteratedDeriv r (fourierSymbol sys i cert b) 0 =
      Complex.I ^ r *
        ∑ j : ι, ((bond sys i j) ^ r : ℂ) * (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ) := by
  have hfun : fourierSymbol sys i cert b =
      ∑ j ∈ (Finset.univ : Finset ι), fun k : ℝ =>
        ((pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j)) := by
    funext k
    unfold fourierSymbol
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfun, iteratedDeriv_sum (I := Finset.univ)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_planeWave_freq]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow]
    ring
  · intro j _
    exact ((contDiff_const.mul (contDiff_planeWave_freq (bond sys i j))).of_le le_top).contDiffAt

/-- **Taylor / Moment Consistency Theorem (傅里叶符号 Taylor 阶数一致性)**:
For the 1D monomial basis `P_q(ξ) = ξ^q`, the derivatives of the Fourier symbol at `k = 0`
satisfy `σ_b^{(r)}(0) = i^r b_r` for every `r : Fin m`. -/
theorem fourierSymbol_iteratedDeriv_zero_monomial {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (r : Fin m) :
    iteratedDeriv r.val (fourierSymbol sys i cert b) 0 =
      Complex.I ^ r.val * (b r : ℂ) := by
  rw [fourierSymbol_iteratedDeriv_zero]
  congr 1
  have horth := pdFunction_orthogonality sys i cert b r
  have hcast :
      (∑ j : ι, sys.basis r (bond sys i j) * pdFunction sys i cert b j * sys.vol j : ℝ) = b r :=
    horth
  have hcastC := congr_arg (fun x : ℝ => (x : ℂ)) hcast
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, hbasis r, Complex.ofReal_pow] at hcastC
  exact hcastC

/-- Standard right-hand side vector for the `p`-th derivative: `b_r = p! · δ_{p,r}`. -/
def derivTarget {m : ℕ} (p : Fin m) : Fin m → ℝ :=
  fun r => if r = p then (Nat.factorial p.val : ℝ) else 0

/-- **Exact `p`-th Derivative Symbol Consistency (`σ_p(k) = (ik)^p + O(k^m)`)**:
At `k = 0`, the `p`-th derivative of `σ_p(k)` equals `p! · i^p`, and all other derivatives
of order `r < m` (`r ≠ p`) vanish identically. -/
theorem fourierSymbol_taylor_match_p {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (p : Fin m) :
    iteratedDeriv p.val (fourierSymbol sys i cert (derivTarget p)) 0 =
      Complex.I ^ p.val * (Nat.factorial p.val : ℂ) := by
  rw [fourierSymbol_iteratedDeriv_zero_monomial sys i cert (derivTarget p) hbasis p]
  simp [derivTarget]

theorem fourierSymbol_taylor_vanish_ne {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (p r : Fin m) (hrp : r ≠ p) :
    iteratedDeriv r.val (fourierSymbol sys i cert (derivTarget p)) 0 = 0 := by
  rw [fourierSymbol_iteratedDeriv_zero_monomial sys i cert (derivTarget p) hbasis r]
  simp [derivTarget, hrp]

/-! ### Uniform Spectral Bound & Parity Properties -/

/-- **Uniform Spectral Bound**:
`‖σ_b(k)‖ ≤ ∑_j |g^b(ξ_{ij})| V_j` for all wavenumbers `k ∈ ℝ`. -/
theorem fourierSymbol_norm_le {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : ℝ) :
    ‖fourierSymbol sys i cert b k‖ ≤ ∑ j : ι, |pdFunction sys i cert b j| * sys.vol j := by
  unfold fourierSymbol
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j))‖ = 1 := by
    have hre : (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [hexp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sys.vol_nonneg j)]

/-- **Hermitian Symmetry**: `conj(σ_b(k)) = σ_b(-k)` for real PD functions. -/
theorem fourierSymbol_conj_neg {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : ℝ) :
    star (fourierSymbol sys i cert b k) = fourierSymbol sys i cert b (-k) := by
  unfold fourierSymbol
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 2
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- **Even Parity → Purely Real Symbol (无数值耗散、纯色散)**:
If the neighborhood has an involution `σ : ι ≃ ι` flipping bonds `ξ_{i, σ j} = -ξ_{i, j}`
while preserving volume and PD function values, then `σ_b(k)` is purely real (`Im σ_b(k) = 0`). -/
theorem fourierSymbol_im_eq_zero_of_even {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (σ : ι ≃ ι)
    (hbond : ∀ j, bond sys i (σ j) = -bond sys i j)
    (hvol : ∀ j, sys.vol (σ j) = sys.vol j)
    (hpd : ∀ j, pdFunction sys i cert b (σ j) = pdFunction sys i cert b j)
    (k : ℝ) :
    (fourierSymbol sys i cert b k).im = 0 := by
  have heq : fourierSymbol sys i cert b (-k) = fourierSymbol sys i cert b k := by
    unfold fourierSymbol
    refine Fintype.sum_equiv σ
      (fun j => (pdFunction sys i cert b j : ℂ) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * Complex.ofReal (bond sys i j)) * (sys.vol j : ℂ))
      (fun j => (pdFunction sys i cert b j : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j)) * (sys.vol j : ℂ))
      fun j => ?_
    rw [hpd j, hvol j, hbond j]
    have hexp : Complex.I * ((-k : ℝ) : ℂ) * Complex.ofReal (bond sys i j) =
        Complex.I * (k : ℂ) * Complex.ofReal (-bond sys i j) := by
      push_cast
      ring
    rw [hexp]
  have hconj : star (fourierSymbol sys i cert b k) = fourierSymbol sys i cert b k := by
    rw [fourierSymbol_conj_neg, heq]
  have him := congr_arg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- **Odd Parity → Purely Imaginary Symbol**:
If the neighborhood involution `σ` flips bonds and negates the PD function, then
`σ_b(k)` is purely imaginary (`Re σ_b(k) = 0`). -/
theorem fourierSymbol_re_eq_zero_of_odd {ι : Type*} [Fintype ι] {m : ℕ}
    (sys : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (σ : ι ≃ ι)
    (hbond : ∀ j, bond sys i (σ j) = -bond sys i j)
    (hvol : ∀ j, sys.vol (σ j) = sys.vol j)
    (hpd : ∀ j, pdFunction sys i cert b (σ j) = -pdFunction sys i cert b j)
    (k : ℝ) :
    (fourierSymbol sys i cert b k).re = 0 := by
  have hneg : fourierSymbol sys i cert b (-k) = -fourierSymbol sys i cert b k := by
    unfold fourierSymbol
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv σ
      (fun j => (pdFunction sys i cert b j : ℂ) *
        Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * Complex.ofReal (bond sys i j)) * (sys.vol j : ℂ))
      (fun j => -((pdFunction sys i cert b j : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j)) * (sys.vol j : ℂ)))
      fun j => ?_
    rw [hpd j, hvol j, hbond j]
    push_cast
    have hexp : Complex.I * -(k : ℂ) * Complex.ofReal (bond sys i j) =
        Complex.I * (k : ℂ) * -Complex.ofReal (bond sys i j) := by ring
    rw [hexp]
    ring
  have hconj : star (fourierSymbol sys i cert b k) = -fourierSymbol sys i cert b k := by
    rw [fourierSymbol_conj_neg, hneg]
  have hre := congr_arg Complex.re hconj
  simp only [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

end FFTPDDO
end PeriLean
