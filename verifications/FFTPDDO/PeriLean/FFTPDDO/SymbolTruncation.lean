import PeriLean.FFTPDDO.Symbol
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

namespace PeriLean
namespace FFTPDDO

/-!
# Explicit δ Truncation Error for 1D & Multi-Dimensional PDDO Fourier Symbols

This module establishes quantitative, non-asymptotic remainder bounds for the PDDO Fourier symbol:
1. **Sharp Complex Exponential Taylor Remainder (`norm_exp_I_mul_sub_taylor_le`)**:
   `‖exp(i t) - ∑_{r < n} (i t)^r / r!‖ ≤ |t|^n / n!` for all `t ∈ ℝ` and `n ∈ ℕ`.
2. **1D Explicit Truncation Error (`fourierSymbol_truncation_error_delta_le`,
   `fourierSymbol_scaled1D_truncation_error_le`)**:
   For the 1D monomial basis of degree `N` (`m = N + 1`), horizon `δ > 0`, and `p ≤ N`,
   `‖σ_p(k) - (i k)^p‖ ≤ (C / (N + 1)!) · δ^(N + 1 - p) · |k|^(N + 1)`,
   with constructive self-similar horizon rescaling yielding an explicit `δ`-independent constant.
3. **Multi-Dimensional Multi-Index Extension (`fourierSymbolMD_truncation_error_delta_le`,
   `fourierSymbolMD_scaledMD_truncation_error_le`)**:
   For `E = Fin d → ℝ` and any injective multi-index monomial basis complete through total degree `N`,
   `‖σ_α(k) - (i k)^α‖ ≤ (C / (N + 1)!) · δ^(N + 1 - |α|) · ‖k‖₂^(N + 1)`,
   together with plane-wave eigenfunction, uniform spectral bound, Hermitian symmetry,
   and constructive multi-D self-similar horizon rescaling.
-/

/-! ### Part 1: Sharp Complex Exponential Taylor Remainder -/

/-- Degree `n - 1` Taylor polynomial of `t ↦ exp(i t)` at `t = 0`. -/
noncomputable def expITaylor (n : ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ Finset.range n, (Complex.I * (t : ℂ)) ^ r / (Nat.factorial r : ℂ)

/-- Taylor remainder `exp(i t) - ∑_{r < n} (i t)^r / r!`. -/
noncomputable def expIRemainder (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ)) - expITaylor n t

private theorem expIRemainder_zero_arg (n : ℕ) (hn : 0 < n) :
    expIRemainder n 0 = 0 := by
  unfold expIRemainder expITaylor
  cases n with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ']
    simp

private theorem hasDerivAt_expIRemainder_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (expIRemainder (n + 1)) (Complex.I * expIRemainder n t) t := by
  unfold expIRemainder expITaylor
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have hc := hlin.cexp
    have hfun : (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) =
        (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) := by
      funext s; congr 1; ring
    rw [hfun]
    have hmul : Complex.I * Complex.exp (Complex.I * (t : ℂ)) =
        Complex.exp ((t : ℂ) * Complex.I) * Complex.I := by
      rw [mul_comm]
      congr 2
      ring
    rw [hmul]
    exact hc
  have hterm : ∀ r ∈ Finset.range (n + 1),
      HasDerivAt (fun s : ℝ => (Complex.I * (s : ℂ)) ^ r / (Nat.factorial r : ℂ))
        (if r = 0 then 0 else Complex.I * ((Complex.I * (t : ℂ)) ^ (r - 1) / (Nat.factorial (r - 1) : ℂ))) t := by
    intro r _
    cases r with
    | zero =>
      simpa using hasDerivAt_const t (1 : ℂ)
    | succ m =>
      have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      have hpow : HasDerivAt (fun s : ℝ => (Complex.I * (s : ℂ)) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (Complex.I * (t : ℂ)) ^ m * Complex.I) t := by
        simpa [Nat.add_sub_cancel] using hlin.fun_pow (m + 1)
      have hdiv := hpow.div_const ((Nat.factorial (m + 1) : ℕ) : ℂ)
      convert hdiv using 1
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac : ((Nat.factorial (m + 1) : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfm : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hfac]
      field_simp [hm1, hfm]
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ r ∈ Finset.range (n + 1), (Complex.I * (s : ℂ)) ^ r / (Nat.factorial r : ℂ))
      (∑ r ∈ Finset.range (n + 1),
        if r = 0 then 0 else Complex.I * ((Complex.I * (t : ℂ)) ^ (r - 1) / (Nat.factorial (r - 1) : ℂ))) t := by
    simpa using HasDerivAt.fun_sum hterm
  have hsum_eq :
      (∑ r ∈ Finset.range (n + 1),
        if r = 0 then 0 else Complex.I * ((Complex.I * (t : ℂ)) ^ (r - 1) / (Nat.factorial (r - 1) : ℂ))) =
        Complex.I * ∑ r ∈ Finset.range n, (Complex.I * (t : ℂ)) ^ r / (Nat.factorial r : ℂ) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, ← Finset.mul_sum]
  rw [hsum_eq] at hsum
  convert hexp.sub hsum using 1
  ring

private theorem expIRemainder_neg (n : ℕ) (t : ℝ) :
    expIRemainder n (-t) = star (expIRemainder n t) := by
  unfold expIRemainder expITaylor
  rw [star_sub, star_sum, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  · congr 1
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    push_cast
    ring_nf

private theorem norm_expIRemainder_nonneg :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ‖expIRemainder n t‖ ≤ t ^ n / (Nat.factorial n : ℝ)
  | 0, t, _ => by
    unfold expIRemainder expITaylor
    have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
    simp [Complex.norm_exp, hre]
  | n + 1, t, ht => by
    let B : ℝ → ℝ := fun s => s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
    let B' : ℝ → ℝ := fun s => s ^ n / (Nat.factorial n : ℝ)
    have hf : ContinuousOn (expIRemainder (n + 1)) (Set.Icc 0 t) := fun s _ =>
      (hasDerivAt_expIRemainder_succ n s).continuousAt.continuousWithinAt
    have hf' : ∀ s ∈ Set.Ico 0 t,
        HasDerivWithinAt (expIRemainder (n + 1)) (Complex.I * expIRemainder n s) (Set.Ici s) s :=
      fun s _ => (hasDerivAt_expIRemainder_succ n s).hasDerivWithinAt
    have ha : ‖expIRemainder (n + 1) 0‖ ≤ B 0 := by
      rw [expIRemainder_zero_arg (n + 1) (Nat.succ_pos n)]
      simp [B]
    have hB : ∀ s : ℝ, HasDerivAt B (B' s) s := by
      intro s
      have hpow : HasDerivAt (fun u : ℝ => u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) s
      have hdiv := hpow.div_const (Nat.factorial (n + 1) : ℝ)
      convert hdiv using 1
      dsimp only [B']
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hfac]
      field_simp [hn1, hfn]
    have hbound : ∀ s ∈ Set.Ico 0 t, ‖Complex.I * expIRemainder n s‖ ≤ B' s := by
      intro s hs
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_expIRemainder_nonneg n s hs.1
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hf hf' ha hB hbound
      (Set.right_mem_Icc.mpr ht)

/-- **Sharp Complex Exponential Taylor Remainder Bound**:
`‖exp(i t) - ∑_{r < n} (i t)^r / r!‖ ≤ |t|^n / n!` for every `n ∈ ℕ` and `t ∈ ℝ`. -/
theorem norm_exp_I_mul_sub_taylor_le (n : ℕ) (t : ℝ) :
    ‖expIRemainder n t‖ ≤ |t| ^ n / (Nat.factorial n : ℝ) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact norm_expIRemainder_nonneg n t ht
  · push Not at ht
    have hneg : 0 ≤ -t := by linarith
    have hnorm : ‖expIRemainder n t‖ = ‖expIRemainder n (-t)‖ := by
      rw [expIRemainder_neg, norm_star]
    rw [hnorm, abs_of_neg ht]
    exact norm_expIRemainder_nonneg n (-t) hneg

/-! ### Part 2: 1D Explicit δ Truncation Error for `fourierSymbol` -/

/-- Exact remainder representation of the 1D PDDO Fourier symbol for the degree-`N` monomial basis. -/
theorem fourierSymbol_sub_taylor_eq {ι : Type*} [Fintype ι] {N : ℕ}
    (sys : PDDOSystem ι (N + 1) ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin (N + 1) → ℝ)
    (hbasis : ∀ q : Fin (N + 1), ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (k : ℝ) :
    fourierSymbol sys i cert b k -
        ∑ r : Fin (N + 1), (b r : ℂ) / (Nat.factorial r.val : ℂ) * (Complex.I * (k : ℂ)) ^ r.val =
      ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
        expIRemainder (N + 1) (k * bond sys i j) * (sys.vol j : ℂ) := by
  have htaylor :
      ∑ r : Fin (N + 1), (b r : ℂ) / (Nat.factorial r.val : ℂ) * (Complex.I * (k : ℂ)) ^ r.val =
        ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
          expITaylor (N + 1) (k * bond sys i j) * (sys.vol j : ℂ) := by
    have horth : ∀ r : Fin (N + 1),
        (b r : ℂ) = ∑ j : ι, Complex.ofReal (bond sys i j) ^ r.val *
          (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ) := by
      intro r
      have h := pdFunction_orthogonality sys i cert b r
      have hC := congr_arg (fun x : ℝ => (x : ℂ)) h
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hbasis r, Complex.ofReal_pow] at hC
      exact hC.symm
    calc
      ∑ r : Fin (N + 1), (b r : ℂ) / (Nat.factorial r.val : ℂ) * (Complex.I * (k : ℂ)) ^ r.val
          = ∑ r : Fin (N + 1),
              (∑ j : ι, Complex.ofReal (bond sys i j) ^ r.val *
                (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ)) /
                (Nat.factorial r.val : ℂ) * (Complex.I * (k : ℂ)) ^ r.val := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [horth r]
      _ = ∑ r : Fin (N + 1), ∑ j : ι,
            (pdFunction sys i cert b j : ℂ) *
              ((Complex.I * ((k * bond sys i j : ℝ) : ℂ)) ^ r.val / (Nat.factorial r.val : ℂ)) *
              (sys.vol j : ℂ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            rw [mul_pow, mul_pow, mul_pow]
            ring
      _ = ∑ j : ι, ∑ r : Fin (N + 1),
            (pdFunction sys i cert b j : ℂ) *
              ((Complex.I * ((k * bond sys i j : ℝ) : ℂ)) ^ r.val / (Nat.factorial r.val : ℂ)) *
              (sys.vol j : ℂ) := Finset.sum_comm
      _ = ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
            (∑ r : Fin (N + 1),
              (Complex.I * ((k * bond sys i j : ℝ) : ℂ)) ^ r.val / (Nat.factorial r.val : ℂ)) *
            (sys.vol j : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
            expITaylor (N + 1) (k * bond sys i j) * (sys.vol j : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold expITaylor
            rw [Fin.sum_univ_eq_sum_range
              (fun r => (Complex.I * ((k * bond sys i j : ℝ) : ℂ)) ^ r / (Nat.factorial r : ℂ)) (N + 1)]
  rw [htaylor]
  unfold fourierSymbol expIRemainder
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp : Complex.I * (k : ℂ) * Complex.ofReal (bond sys i j) =
      Complex.I * ((k * bond sys i j : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp]
  ring

/-- General 1D explicit truncation error bound for arbitrary target `b : Fin (N + 1) → ℝ`. -/
theorem fourierSymbol_general_truncation_error_le {ι : Type*} [Fintype ι] {N : ℕ}
    (sys : PDDOSystem ι (N + 1) ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin (N + 1) → ℝ)
    (hbasis : ∀ q : Fin (N + 1), ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (k : ℝ) :
    ‖fourierSymbol sys i cert b k -
        ∑ r : Fin (N + 1), (b r : ℂ) / (Nat.factorial r.val : ℂ) * (Complex.I * (k : ℂ)) ^ r.val‖ ≤
      |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert b j| * |bond sys i j| ^ (N + 1) * sys.vol j := by
  rw [fourierSymbol_sub_taylor_eq sys i cert b hbasis k]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sys.vol_nonneg j)]
  have hrem := norm_exp_I_mul_sub_taylor_le (N + 1) (k * bond sys i j)
  rw [abs_mul, mul_pow] at hrem
  have h1 : |pdFunction sys i cert b j| * ‖expIRemainder (N + 1) (k * bond sys i j)‖ * sys.vol j ≤
      |pdFunction sys i cert b j| * (|k| ^ (N + 1) * |bond sys i j| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) *
        sys.vol j := by
    have hv := sys.vol_nonneg j
    gcongr
  refine h1.trans_eq ?_
  ring

private theorem sum_derivTarget_taylor {N : ℕ} (p : Fin (N + 1)) (k : ℝ) :
    ∑ r : Fin (N + 1),
        (derivTarget p r : ℂ) / (Nat.factorial r.val : ℂ) * (Complex.I * (k : ℂ)) ^ r.val =
      (Complex.I * (k : ℂ)) ^ p.val := by
  rw [Finset.sum_eq_single p]
  · have hfac : (Nat.factorial p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.val)
    simp [derivTarget, hfac]
  · intro r _ hrp
    simp [derivTarget, hrp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- **1D Moment-Weighted Truncation Error Bound**:
`‖σ_p(k) - (i k)^p‖ ≤ (|k|^(N+1) / (N+1)!) · ∑_j |g^p(ξ_{ij})| |ξ_{ij}|^(N+1) V_j`. -/
theorem fourierSymbol_truncation_error_le {ι : Type*} [Fintype ι] {N : ℕ}
    (sys : PDDOSystem ι (N + 1) ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (hbasis : ∀ q : Fin (N + 1), ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (p : Fin (N + 1)) (k : ℝ) :
    ‖fourierSymbol sys i cert (derivTarget p) k - (Complex.I * (k : ℂ)) ^ p.val‖ ≤
      |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * |bond sys i j| ^ (N + 1) * sys.vol j := by
  simpa [sum_derivTarget_taylor] using
    fourierSymbol_general_truncation_error_le sys i cert (derivTarget p) hbasis k

/-- **1D Horizon Truncation Error Bound**:
When `g^p(ξ_{ij}) = 0` outside `|ξ_{ij}| ≤ δ`,
`‖σ_p(k) - (i k)^p‖ ≤ (δ^(N+1) |k|^(N+1) / (N+1)!) · ∑_j |g^p(ξ_{ij})| V_j`. -/
theorem fourierSymbol_truncation_error_horizon_le {ι : Type*} [Fintype ι] {N : ℕ}
    (sys : PDDOSystem ι (N + 1) ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (hbasis : ∀ q : Fin (N + 1), ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (p : Fin (N + 1)) {δ : ℝ}
    (hsupp : ∀ j : ι, pdFunction sys i cert (derivTarget p) j ≠ 0 → |bond sys i j| ≤ δ)
    (k : ℝ) :
    ‖fourierSymbol sys i cert (derivTarget p) k - (Complex.I * (k : ℂ)) ^ p.val‖ ≤
      δ ^ (N + 1) * |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j := by
  refine (fourierSymbol_truncation_error_le sys i cert hbasis p k).trans ?_
  have hsum :
      ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * |bond sys i j| ^ (N + 1) * sys.vol j ≤
        δ ^ (N + 1) * ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hg : pdFunction sys i cert (derivTarget p) j = 0
    · simp [hg]
    · have hb : |bond sys i j| ^ (N + 1) ≤ δ ^ (N + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (hsupp j hg) (N + 1)
      have h1 : |pdFunction sys i cert (derivTarget p) j| * |bond sys i j| ^ (N + 1) * sys.vol j ≤
          |pdFunction sys i cert (derivTarget p) j| * δ ^ (N + 1) * sys.vol j := by
        have hv := sys.vol_nonneg j
        gcongr
      refine h1.trans_eq ?_
      ring
  have hfac : 0 ≤ |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by positivity
  calc
    |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * |bond sys i j| ^ (N + 1) * sys.vol j
        ≤ |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
            (δ ^ (N + 1) * ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j) :=
          mul_le_mul_of_nonneg_left hsum hfac
    _ = δ ^ (N + 1) * |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
          ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j := by ring

/-- **1D Explicit `O(δ^(N+1-p) |k|^(N+1))` Symbol Remainder Bound**:
Given horizon `δ > 0` and `L¹` scaling bound `δ^p ∑_j |g^p(ξ_{ij})| V_j ≤ C`,
`‖σ_p(k) - (i k)^p‖ ≤ (C / (N+1)!) · δ^(N + 1 - p) · |k|^(N + 1)`. -/
theorem fourierSymbol_truncation_error_delta_le {ι : Type*} [Fintype ι] {N : ℕ}
    (sys : PDDOSystem ι (N + 1) ℝ) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (hbasis : ∀ q : Fin (N + 1), ∀ ξ : ℝ, sys.basis q ξ = ξ ^ q.val)
    (p : Fin (N + 1)) {δ C : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ j : ι, pdFunction sys i cert (derivTarget p) j ≠ 0 → |bond sys i j| ≤ δ)
    (hL1 : δ ^ p.val * (∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j) ≤ C)
    (k : ℝ) :
    ‖fourierSymbol sys i cert (derivTarget p) k - (Complex.I * (k : ℂ)) ^ p.val‖ ≤
      C / (Nat.factorial (N + 1) : ℝ) * δ ^ (N + 1 - p.val) * |k| ^ (N + 1) := by
  refine (fourierSymbol_truncation_error_horizon_le sys i cert hbasis p hsupp k).trans ?_
  have hpow : δ ^ (N + 1) = δ ^ (N + 1 - p.val) * δ ^ p.val := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt p.isLt)]
  rw [hpow]
  have hnonneg : 0 ≤ δ ^ (N + 1 - p.val) * |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
    positivity
  calc
    δ ^ (N + 1 - p.val) * δ ^ p.val * |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j
        = (δ ^ (N + 1 - p.val) * |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) *
            (δ ^ p.val * ∑ j : ι, |pdFunction sys i cert (derivTarget p) j| * sys.vol j) := by ring
    _ ≤ (δ ^ (N + 1 - p.val) * |k| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hL1 hnonneg
    _ = C / (Nat.factorial (N + 1) : ℝ) * δ ^ (N + 1 - p.val) * |k| ^ (N + 1) := by ring

/-! ### Part 3: 1D Self-Similar Horizon Rescaling -/

/-- Rescale a 1D reference PDDO system by horizon `δ` and volume factor `s ≥ 0`. -/
def scaledSystem1D {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (δ s : ℝ) (hs : 0 ≤ s) : PDDOSystem ι m ℝ where
  pos := fun j => δ * ref.pos j
  vol := fun j => s * ref.vol j
  weight := ref.weight
  basis := ref.basis
  vol_nonneg := fun j => mul_nonneg hs (ref.vol_nonneg j)

theorem bond_scaledSystem1D {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (δ s : ℝ) (hs : 0 ≤ s) (i j : ι) :
    bond (scaledSystem1D ref δ s hs) i j = δ * bond ref i j := by
  unfold bond scaledSystem1D
  dsimp only
  ring

/-- Shape matrix scaling law for the 1D monomial basis:
`(A_i^(δ))_{q,r} = s · δ^(q + r) · (A_i^ref)_{q,r}`. -/
theorem shapeMatrix_scaledSystem1D_apply {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (i : ι)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, ref.basis q ξ = ξ ^ q.val)
    (δ s : ℝ) (hs : 0 ≤ s) (q r : Fin m) :
    shapeMatrix (scaledSystem1D ref δ s hs) i q r =
      s * δ ^ q.val * δ ^ r.val * shapeMatrix ref i q r := by
  simp only [shapeMatrix_apply, bond_scaledSystem1D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [scaledSystem1D, hbasis, mul_pow]
  ring

/-- Constructive `ShapeMatrixCertificate` for the `δ`-rescaled 1D system from a reference certificate. -/
noncomputable def scaledShapeMatrixCertificate1D {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, ref.basis q ξ = ξ ^ q.val)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) :
    ShapeMatrixCertificate (scaledSystem1D ref δ s hs.le) i where
  invMatrix := Matrix.of fun q r => cert.invMatrix q r / (s * δ ^ q.val * δ ^ r.val)
  left_inverse := by
    ext q r
    simp only [Matrix.mul_apply, Matrix.of_apply, shapeMatrix_scaledSystem1D_apply ref i hbasis δ s hs.le,
      Matrix.one_apply]
    have hmul : ∑ k : Fin m, cert.invMatrix q k / (s * δ ^ q.val * δ ^ k.val) *
        (s * δ ^ k.val * δ ^ r.val * shapeMatrix ref i k r) =
        (δ ^ r.val / δ ^ q.val) * (cert.invMatrix * shapeMatrix ref i) q r := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdk : δ ^ k.val ≠ 0 := pow_ne_zero _ hδ
      have hdq : δ ^ q.val ≠ 0 := pow_ne_zero _ hδ
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp [hs0, hdk, hdq]
    rw [hmul, cert.left_inverse, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hdq : δ ^ q.val ≠ 0 := pow_ne_zero _ hδ
      simp [hdq]
    · simp
  right_inverse := by
    ext q r
    simp only [Matrix.mul_apply, Matrix.of_apply, shapeMatrix_scaledSystem1D_apply ref i hbasis δ s hs.le,
      Matrix.one_apply]
    have hmul : ∑ k : Fin m, (s * δ ^ q.val * δ ^ k.val * shapeMatrix ref i q k) *
        (cert.invMatrix k r / (s * δ ^ k.val * δ ^ r.val)) =
        (δ ^ q.val / δ ^ r.val) * (shapeMatrix ref i * cert.invMatrix) q r := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdk : δ ^ k.val ≠ 0 := pow_ne_zero _ hδ
      have hdr : δ ^ r.val ≠ 0 := pow_ne_zero _ hδ
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp [hs0, hdk, hdr]
    rw [hmul, cert.right_inverse, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hdq : δ ^ q.val ≠ 0 := pow_ne_zero _ hδ
      simp [hdq]
    · simp

/-- Exact PD-function scaling law in 1D:
`g^p_(δ)(ξ_{ij}) = (1 / (s · δ^p)) g^p_ref(η_{ij})`. -/
theorem pdFunction_scaled1D_eq {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, ref.basis q ξ = ξ ^ q.val)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) (p : Fin m) (j : ι) :
    pdFunction (scaledSystem1D ref δ s hs.le) i
        (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) j =
      pdFunction ref i cert (derivTarget p) j / (s * δ ^ p.val) := by
  have hcoeff : ∀ q : Fin m,
      pddoCoeffs (scaledSystem1D ref δ s hs.le) i
        (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) q =
        pddoCoeffs ref i cert (derivTarget p) q / (s * δ ^ q.val * δ ^ p.val) := by
    intro q
    unfold pddoCoeffs scaledShapeMatrixCertificate1D
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single p]
    · ring
    · intro r _ hrp; simp [derivTarget, hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro r _ hrp; simp [derivTarget, hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  unfold pdFunction basisVec
  simp only [dotProduct]
  have hterm :
      ∑ q : Fin m,
          pddoCoeffs (scaledSystem1D ref δ s hs.le) i
              (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) q *
            (scaledSystem1D ref δ s hs.le).basis q (bond (scaledSystem1D ref δ s hs.le) i j) =
        (∑ q : Fin m, pddoCoeffs ref i cert (derivTarget p) q * ref.basis q (bond ref i j)) /
          (s * δ ^ p.val) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hcoeff q, bond_scaledSystem1D]
    simp only [scaledSystem1D, hbasis, mul_pow]
    have hdq : δ ^ q.val ≠ 0 := pow_ne_zero _ hδ
    have hdp : δ ^ p.val ≠ 0 := pow_ne_zero _ hδ
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp [hs0, hdq, hdp]
  rw [hterm]
  simp only [scaledSystem1D]
  ring

/-- Exact volume-weighted PD-function scaling law in 1D:
`g^p_(δ)(ξ_{ij}) V_j^(δ) = δ^(-p) g^p_ref(η_{ij}) V_j^ref`. -/
theorem pdFunction_scaled1D_mul_vol {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, ref.basis q ξ = ξ ^ q.val)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) (p : Fin m) (j : ι) :
    pdFunction (scaledSystem1D ref δ s hs.le) i
        (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) j *
        (scaledSystem1D ref δ s hs.le).vol j =
      pdFunction ref i cert (derivTarget p) j * ref.vol j / δ ^ p.val := by
  rw [pdFunction_scaled1D_eq ref i cert hbasis hδ hs p j]
  simp only [scaledSystem1D]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hdp : δ ^ p.val ≠ 0 := pow_ne_zero _ hδ
  field_simp [hs0, hdp]

/-- Exact 1D Fourier symbol scaling law: `σ_p^(δ)(k) = δ^(-p) σ_p^ref(δ k)`. -/
theorem fourierSymbol_scaled1D_eq {ι : Type*} [Fintype ι] {m : ℕ}
    (ref : PDDOSystem ι m ℝ) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (hbasis : ∀ q : Fin m, ∀ ξ : ℝ, ref.basis q ξ = ξ ^ q.val)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) (p : Fin m) (k : ℝ) :
    fourierSymbol (scaledSystem1D ref δ s hs.le) i
        (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) k =
      ((δ ^ p.val : ℝ) : ℂ)⁻¹ * fourierSymbol ref i cert (derivTarget p) (δ * k) := by
  unfold fourierSymbol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpd := pdFunction_scaled1D_mul_vol ref i cert hbasis hδ hs p j
  have hpdC := congr_arg (fun x : ℝ => (x : ℂ)) hpd
  simp only [Complex.ofReal_mul, Complex.ofReal_div] at hpdC
  have hexp :
      Complex.I * (k : ℂ) * Complex.ofReal (bond (scaledSystem1D ref δ s hs.le) i j) =
        Complex.I * ((δ * k : ℝ) : ℂ) * Complex.ofReal (bond ref i j) := by
    rw [bond_scaledSystem1D]
    push_cast
    ring
  rw [hexp]
  calc
    (pdFunction (scaledSystem1D ref δ s hs.le) i
        (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) j : ℂ) *
        Complex.exp (Complex.I * ((δ * k : ℝ) : ℂ) * Complex.ofReal (bond ref i j)) *
        ((scaledSystem1D ref δ s hs.le).vol j : ℂ)
        = ((pdFunction (scaledSystem1D ref δ s hs.le) i
            (scaledShapeMatrixCertificate1D ref i cert hbasis hδ hs) (derivTarget p) j : ℂ) *
            ((scaledSystem1D ref δ s hs.le).vol j : ℂ)) *
            Complex.exp (Complex.I * ((δ * k : ℝ) : ℂ) * Complex.ofReal (bond ref i j)) := by ring
    _ = ((pdFunction ref i cert (derivTarget p) j : ℂ) * (ref.vol j : ℂ) / ((δ ^ p.val : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((δ * k : ℝ) : ℂ) * Complex.ofReal (bond ref i j)) := by
          rw [hpdC]
    _ = ((δ ^ p.val : ℝ) : ℂ)⁻¹ *
          ((pdFunction ref i cert (derivTarget p) j : ℂ) *
            Complex.exp (Complex.I * ((δ * k : ℝ) : ℂ) * Complex.ofReal (bond ref i j)) *
            (ref.vol j : ℂ)) := by
          rw [div_eq_mul_inv]
          ring

/-- **1D Self-Similar Explicit `O(δ^(N+1-p) |k|^(N+1))` Truncation Bound**:
For a unit-horizon reference stencil (`|η_{ij}| ≤ 1` on support) rescaled by `δ > 0`,
`‖σ_p^(δ)(k) - (i k)^p‖ ≤ (C_ref / (N+1)!) · δ^(N+1-p) · |k|^(N+1)`,
where `C_ref = ∑_j |g^p_ref(η_{ij})| V_j^ref` is completely independent of `δ` and `s`. -/
theorem fourierSymbol_scaled1D_truncation_error_le {ι : Type*} [Fintype ι] {N : ℕ}
    (ref : PDDOSystem ι (N + 1) ℝ) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (hbasis : ∀ q : Fin (N + 1), ∀ ξ : ℝ, ref.basis q ξ = ξ ^ q.val)
    (p : Fin (N + 1)) {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hunit : ∀ j : ι, pdFunction ref i cert (derivTarget p) j ≠ 0 → |bond ref i j| ≤ 1)
    (k : ℝ) :
    ‖fourierSymbol (scaledSystem1D ref δ s hs.le) i
        (scaledShapeMatrixCertificate1D ref i cert hbasis (ne_of_gt hδ) hs) (derivTarget p) k -
        (Complex.I * (k : ℂ)) ^ p.val‖ ≤
      (∑ j : ι, |pdFunction ref i cert (derivTarget p) j| * ref.vol j) /
        (Nat.factorial (N + 1) : ℝ) * δ ^ (N + 1 - p.val) * |k| ^ (N + 1) := by
  let sysδ := scaledSystem1D ref δ s hs.le
  let certδ := scaledShapeMatrixCertificate1D ref i cert hbasis (ne_of_gt hδ) hs
  have hsupp : ∀ j : ι, pdFunction sysδ i certδ (derivTarget p) j ≠ 0 → |bond sysδ i j| ≤ δ := by
    intro j hj
    rw [bond_scaledSystem1D, abs_mul, abs_of_pos hδ]
    have hpd := pdFunction_scaled1D_eq ref i cert hbasis (ne_of_gt hδ) hs p j
    have href_ne : pdFunction ref i cert (derivTarget p) j ≠ 0 := by
      intro href0
      rw [href0, zero_div] at hpd
      exact hj hpd
    simpa using mul_le_mul_of_nonneg_left (hunit j href_ne) hδ.le
  have hL1 : δ ^ p.val * (∑ j : ι, |pdFunction sysδ i certδ (derivTarget p) j| * sysδ.vol j) ≤
      ∑ j : ι, |pdFunction ref i cert (derivTarget p) j| * ref.vol j := by
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hpd := pdFunction_scaled1D_mul_vol ref i cert hbasis (ne_of_gt hδ) hs p j
    have h1 : |pdFunction sysδ i certδ (derivTarget p) j| * sysδ.vol j =
        |pdFunction sysδ i certδ (derivTarget p) j * sysδ.vol j| := by
      rw [abs_mul, abs_of_nonneg (sysδ.vol_nonneg j)]
    have h2 : |pdFunction ref i cert (derivTarget p) j| * ref.vol j =
        |pdFunction ref i cert (derivTarget p) j * ref.vol j| := by
      rw [abs_mul, abs_of_nonneg (ref.vol_nonneg j)]
    rw [h1, h2, hpd, abs_div, abs_of_pos (pow_pos hδ p.val)]
    have hdp : δ ^ p.val ≠ 0 := pow_ne_zero _ (ne_of_gt hδ)
    field_simp [hdp]
  exact fourierSymbol_truncation_error_delta_le sysδ i certδ hbasis p hδ hsupp hL1 k

/-! ### Part 4: Multi-Dimensional Multi-Index Basis & Fourier Symbol (`Fin d → ℝ`) -/

/-- Total degree `|α| = ∑_c α_c` of a multi-index `α : Fin d → ℕ`. -/
def multiDeg {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ c : Fin d, α c

/-- Multi-index factorial `α! = ∏_c (α_c)!`. -/
def multiFact {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∏ c : Fin d, Nat.factorial (α c)

theorem multiFact_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiFact α :=
  Finset.prod_pos fun c _ => Nat.factorial_pos (α c)

theorem multiFact_ne_zero {d : ℕ} (α : Fin d → ℕ) : multiFact α ≠ 0 :=
  ne_of_gt (multiFact_pos α)

/-- Multi-index monomial `x^α = ∏_c x_c^(α_c)`. -/
def multiMonomial {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ c : Fin d, x c ^ α c

theorem multiMonomial_smul {d : ℕ} (α : Fin d → ℕ) (δ : ℝ) (x : Fin d → ℝ) :
    multiMonomial α (δ • x) = δ ^ multiDeg α * multiMonomial α x := by
  unfold multiMonomial multiDeg
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Exact multi-dimensional differential Fourier symbol `(i k)^α = ∏_c (i k_c)^(α_c)`. -/
noncomputable def exactMultiSymbol {d : ℕ} (α : Fin d → ℕ) (k : Fin d → ℝ) : ℂ :=
  ∏ c : Fin d, (Complex.I * (k c : ℂ)) ^ α c

theorem exactMultiSymbol_eq {d : ℕ} (α : Fin d → ℕ) (k : Fin d → ℝ) :
    exactMultiSymbol α k = Complex.I ^ multiDeg α * (multiMonomial α k : ℂ) := by
  unfold exactMultiSymbol multiDeg multiMonomial
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod,
    Complex.ofReal_pow]

/-- Euclidean norm `‖v‖₂ = √(∑_c v_c²)` on `Fin d → ℝ`. -/
noncomputable def euclidNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ c : Fin d, v c ^ 2)

theorem euclidNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

theorem euclidNorm_smul {d : ℕ} (δ : ℝ) (v : Fin d → ℝ) :
    euclidNorm (δ • v) = |δ| * euclidNorm v := by
  unfold euclidNorm
  have hsum : ∑ c : Fin d, (δ * v c) ^ 2 = δ ^ 2 * ∑ c : Fin d, v c ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [Pi.smul_apply, smul_eq_mul, hsum, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

/-- Cauchy-Schwarz inequality for `dotProduct` and `euclidNorm`. -/
theorem abs_dotProduct_le_euclidNorm {d : ℕ} (k ξ : Fin d → ℝ) :
    |dotProduct k ξ| ≤ euclidNorm k * euclidNorm ξ := by
  unfold dotProduct euclidNorm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) k ξ
  have hk : 0 ≤ ∑ c : Fin d, k c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hξ : 0 ≤ ∑ c : Fin d, ξ c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  calc
    |∑ c : Fin d, k c * ξ c| = Real.sqrt ((∑ c : Fin d, k c * ξ c) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ c : Fin d, k c ^ 2) * ∑ c : Fin d, ξ c ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ c : Fin d, k c ^ 2) * Real.sqrt (∑ c : Fin d, ξ c ^ 2) := Real.sqrt_mul hk _

/-- Multi-dimensional plane wave `e_k(x) = exp(i (k · x))`. -/
noncomputable def planeWaveMD {d : ℕ} (k x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * Complex.ofReal (dotProduct k x))

/-- Complexified multi-dimensional PDDO operator. -/
noncomputable def pddoOperatorCMD {ι : Type*} [Fintype ι] {m d : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (f : ι → ℂ) : ℂ :=
  ∑ j : ι, f j * (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ)

/-- **Multi-Dimensional Fourier Symbol** of a PDDO operator at particle `i`:
`σ_b(k) = ∑_j g^b(ξ_{ij}) exp(i (k · ξ_{ij})) V_j`. -/
noncomputable def fourierSymbolMD {ι : Type*} [Fintype ι] {m d : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : Fin d → ℝ) : ℂ :=
  ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
    Complex.exp (Complex.I * Complex.ofReal (dotProduct k (bond sys i j))) * (sys.vol j : ℂ)

/-- **Multi-Dimensional Plane-Wave Eigenfunction Theorem**:
`D^b (e^{i k · x})(x_i) = σ_b(k) e^{i k · x_i}`. -/
theorem pddoOperatorCMD_planeWaveMD {ι : Type*} [Fintype ι] {m d : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : Fin d → ℝ) :
    pddoOperatorCMD sys i cert b (fun j => planeWaveMD k (sys.pos j)) =
      fourierSymbolMD sys i cert b k * planeWaveMD k (sys.pos i) := by
  unfold pddoOperatorCMD fourierSymbolMD planeWaveMD
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdot : dotProduct k (sys.pos j) = dotProduct k (bond sys i j) + dotProduct k (sys.pos i) := by
    unfold bond
    rw [← dotProduct_add]
    congr 1
    ext c
    simp
  have hexp :
      Complex.exp (Complex.I * Complex.ofReal (dotProduct k (sys.pos j))) =
        Complex.exp (Complex.I * Complex.ofReal (dotProduct k (bond sys i j))) *
          Complex.exp (Complex.I * Complex.ofReal (dotProduct k (sys.pos i))) := by
    rw [hdot, Complex.ofReal_add, mul_add, Complex.exp_add]
  dsimp only
  rw [hexp]
  ring

/-- **Multi-Dimensional Uniform Spectral Bound**:
`‖σ_b(k)‖ ≤ ∑_j |g^b(ξ_{ij})| V_j` for all wavevectors `k ∈ ℝ^d`. -/
theorem fourierSymbolMD_norm_le {ι : Type*} [Fintype ι] {m d : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : Fin d → ℝ) :
    ‖fourierSymbolMD sys i cert b k‖ ≤ ∑ j : ι, |pdFunction sys i cert b j| * sys.vol j := by
  unfold fourierSymbolMD
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  have hexp : ‖Complex.exp (Complex.I * Complex.ofReal (dotProduct k (bond sys i j)))‖ = 1 := by
    have hre : (Complex.I * Complex.ofReal (dotProduct k (bond sys i j))).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [hexp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sys.vol_nonneg j)]

/-- **Multi-Dimensional Hermitian Symmetry**: `conj(σ_b(k)) = σ_b(-k)`. -/
theorem fourierSymbolMD_conj_neg {ι : Type*} [Fintype ι] {m d : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ) (k : Fin d → ℝ) :
    star (fourierSymbolMD sys i cert b k) = fourierSymbolMD sys i cert b (-k) := by
  unfold fourierSymbolMD
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 2
  rw [neg_dotProduct, Complex.ofReal_neg]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### Part 5: Multinomial Expansion & Multi-Dimensional Truncation Error Bounds -/

/-- Multinomial expansion of `(i (k · ξ))^r / r!` over multi-indices of total degree `r`. -/
theorem pow_I_dotProduct_div_factorial_eq_sum_piAntidiag {d : ℕ}
    (k ξ : Fin d → ℝ) (r : ℕ) :
    (Complex.I * Complex.ofReal (dotProduct k ξ)) ^ r / (Nat.factorial r : ℂ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) r,
        exactMultiSymbol α k / (multiFact α : ℂ) * (multiMonomial α ξ : ℂ) := by
  have hsum : Complex.I * Complex.ofReal (dotProduct k ξ) =
      ∑ c : Fin d, (Complex.I * (k c : ℂ)) * (ξ c : ℂ) := by
    unfold dotProduct
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.ofReal_mul]
    ring
  rw [hsum, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ c : Fin d, α c = r := (Finset.mem_piAntidiag.mp hα).1
  have hspec : (multiFact α : ℂ) * (Nat.multinomial (Finset.univ : Finset (Fin d)) α : ℂ) =
      (Nat.factorial r : ℂ) := by
    have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) α
    rw [hdeg] at hnat
    unfold multiFact
    exact_mod_cast hnat
  have hprod : ∏ c : Fin d, ((Complex.I * (k c : ℂ)) * (ξ c : ℂ)) ^ α c =
      exactMultiSymbol α k * (multiMonomial α ξ : ℂ) := by
    unfold exactMultiSymbol multiMonomial
    simp only [mul_pow, Finset.prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [hprod]
  have hfa : (multiFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_ne_zero α)
  have hmn : (Nat.multinomial (Finset.univ : Finset (Fin d)) α : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  rw [← hspec]
  field_simp [hfa, hmn]

/-- Canonical target vector for the multi-index derivative `∂^{idx p}`:
`b_r = (idx p)! · δ_{p, r}`. -/
def derivTargetMD {m d : ℕ} (idx : Fin m → Fin d → ℕ) (p : Fin m) : Fin m → ℝ :=
  fun r => if r = p then (multiFact (idx p) : ℝ) else 0

/-- Exact remainder identity for multi-dimensional PDDO with any injective multi-index monomial
basis complete through total degree `N`. -/
theorem fourierSymbolMD_sub_taylor_eq {ι : Type*} [Fintype ι] {m d N : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, sys.basis q ξ = multiMonomial (idx q) ξ)
    (hinj : Function.Injective idx)
    (hcomplete : ∀ α : Fin d → ℕ, multiDeg α ≤ N → ∃ q : Fin m, idx q = α)
    (k : Fin d → ℝ) :
    fourierSymbolMD sys i cert b k -
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
          (b q : ℂ) / (multiFact (idx q) : ℂ) * exactMultiSymbol (idx q) k =
      ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
        expIRemainder (N + 1) (dotProduct k (bond sys i j)) * (sys.vol j : ℂ) := by
  -- Step 1: Rewrite the degree-N Taylor sum over `r ∈ range (N + 1)` as a sum over `q` with `multiDeg (idx q) ≤ N`
  have htaylor :
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
          (b q : ℂ) / (multiFact (idx q) : ℂ) * exactMultiSymbol (idx q) k =
        ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
          expITaylor (N + 1) (dotProduct k (bond sys i j)) * (sys.vol j : ℂ) := by
    have hinner : ∀ j : ι,
        expITaylor (N + 1) (dotProduct k (bond sys i j)) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
            exactMultiSymbol (idx q) k / (multiFact (idx q) : ℂ) *
              (multiMonomial (idx q) (bond sys i j) : ℂ) := by
      intro j
      unfold expITaylor
      simp_rw [pow_I_dotProduct_div_factorial_eq_sum_piAntidiag]
      rw [← Finset.sum_biUnion]
      · refine (Finset.sum_nbij'
          (fun q => idx q)
          (fun α => if h : multiDeg α ≤ N then Classical.choose (hcomplete α h) else ⟨0, by
            by_cases hm : 0 < m
            · exact hm
            · exfalso
              have h0 := hcomplete (fun _ => 0) (by simp [multiDeg])
              rcases h0 with ⟨q, _⟩
              exact hm (Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt)⟩)
          ?_ ?_ ?_ ?_ ?_).symm
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine Finset.mem_biUnion.mpr ⟨multiDeg (idx q), Finset.mem_range.mpr (Nat.lt_succ_of_le hq), ?_⟩
          exact Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩
        · intro α hα
          rcases Finset.mem_biUnion.mp hα with ⟨r, hr, hαr⟩
          have hdeg : multiDeg α = r := (Finset.mem_piAntidiag.mp hαr).1
          have hle : multiDeg α ≤ N := by
            rw [hdeg]
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          simp only [hle, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Classical.choose_spec (hcomplete α hle)]
          exact hle
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [hq, ↓reduceDIte]
          exact hinj (Classical.choose_spec (hcomplete (idx q) hq))
        · intro α hα
          rcases Finset.mem_biUnion.mp hα with ⟨r, hr, hαr⟩
          have hdeg : multiDeg α = r := (Finset.mem_piAntidiag.mp hαr).1
          have hle : multiDeg α ≤ N := by
            rw [hdeg]
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          simp only [hle, ↓reduceDIte]
          exact Classical.choose_spec (hcomplete α hle)
        · intro q _
          rfl
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro α h1 h2
        exact hne ((Finset.mem_piAntidiag.mp h1).1.symm.trans (Finset.mem_piAntidiag.mp h2).1)
    have horth : ∀ q : Fin m,
        (b q : ℂ) = ∑ j : ι, (multiMonomial (idx q) (bond sys i j) : ℂ) *
          (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ) := by
      intro q
      have h := pdFunction_orthogonality sys i cert b q
      have hC := congr_arg (fun x : ℝ => (x : ℂ)) h
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, hbasis q] at hC
      exact hC.symm
    calc
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
          (b q : ℂ) / (multiFact (idx q) : ℂ) * exactMultiSymbol (idx q) k
          = ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
              (∑ j : ι, (multiMonomial (idx q) (bond sys i j) : ℂ) *
                (pdFunction sys i cert b j : ℂ) * (sys.vol j : ℂ)) /
                (multiFact (idx q) : ℂ) * exactMultiSymbol (idx q) k := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [horth q]
      _ = ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N), ∑ j : ι,
            (pdFunction sys i cert b j : ℂ) *
              (exactMultiSymbol (idx q) k / (multiFact (idx q) : ℂ) *
                (multiMonomial (idx q) (bond sys i j) : ℂ)) * (sys.vol j : ℂ) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = ∑ j : ι, ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
            (pdFunction sys i cert b j : ℂ) *
              (exactMultiSymbol (idx q) k / (multiFact (idx q) : ℂ) *
                (multiMonomial (idx q) (bond sys i j) : ℂ)) * (sys.vol j : ℂ) := Finset.sum_comm
      _ = ∑ j : ι, (pdFunction sys i cert b j : ℂ) *
            expITaylor (N + 1) (dotProduct k (bond sys i j)) * (sys.vol j : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hinner j, Finset.mul_sum, Finset.sum_mul]
  rw [htaylor]
  unfold fourierSymbolMD expIRemainder
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- General multi-dimensional explicit truncation error bound for arbitrary target `b : Fin m → ℝ`. -/
theorem fourierSymbolMD_general_truncation_error_le {ι : Type*} [Fintype ι] {m d N : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i) (b : Fin m → ℝ)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, sys.basis q ξ = multiMonomial (idx q) ξ)
    (hinj : Function.Injective idx)
    (hcomplete : ∀ α : Fin d → ℕ, multiDeg α ≤ N → ∃ q : Fin m, idx q = α)
    (k : Fin d → ℝ) :
    ‖fourierSymbolMD sys i cert b k -
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
          (b q : ℂ) / (multiFact (idx q) : ℂ) * exactMultiSymbol (idx q) k‖ ≤
      1 / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert b j| * |dotProduct k (bond sys i j)| ^ (N + 1) * sys.vol j := by
  rw [fourierSymbolMD_sub_taylor_eq sys i cert b idx hbasis hinj hcomplete k]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sys.vol_nonneg j)]
  have hrem := norm_exp_I_mul_sub_taylor_le (N + 1) (dotProduct k (bond sys i j))
  have h1 : |pdFunction sys i cert b j| * ‖expIRemainder (N + 1) (dotProduct k (bond sys i j))‖ *
      sys.vol j ≤
      |pdFunction sys i cert b j| *
        (|dotProduct k (bond sys i j)| ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * sys.vol j := by
    have hv := sys.vol_nonneg j
    gcongr
  refine h1.trans_eq ?_
  ring

private theorem sum_derivTargetMD_taylor {m d N : ℕ}
    (idx : Fin m → Fin d → ℕ) (p : Fin m) (hp : multiDeg (idx p) ≤ N) (k : Fin d → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin m => multiDeg (idx q) ≤ N),
        (derivTargetMD idx p q : ℂ) / (multiFact (idx q) : ℂ) * exactMultiSymbol (idx q) k =
      exactMultiSymbol (idx p) k := by
  rw [Finset.sum_eq_single p]
  · have hfac : (multiFact (idx p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFact_ne_zero (idx p))
    simp [derivTargetMD, hfac]
  · intro q _ hqp
    simp [derivTargetMD, hqp]
  · intro hnotmem
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩) hnotmem

/-- **Multi-Dimensional Directional Moment Remainder Bound** for `∂^{idx p}`:
`‖σ_p(k) - (i k)^{idx p}‖ ≤ (1 / (N+1)!) · ∑_j |g^p(ξ_{ij})| |k · ξ_{ij}|^(N+1) V_j`. -/
theorem fourierSymbolMD_truncation_error_le {ι : Type*} [Fintype ι] {m d N : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, sys.basis q ξ = multiMonomial (idx q) ξ)
    (hinj : Function.Injective idx)
    (hcomplete : ∀ α : Fin d → ℕ, multiDeg α ≤ N → ∃ q : Fin m, idx q = α)
    (p : Fin m) (hp : multiDeg (idx p) ≤ N) (k : Fin d → ℝ) :
    ‖fourierSymbolMD sys i cert (derivTargetMD idx p) k - exactMultiSymbol (idx p) k‖ ≤
      1 / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
          |dotProduct k (bond sys i j)| ^ (N + 1) * sys.vol j := by
  simpa [sum_derivTargetMD_taylor idx p hp k] using
    fourierSymbolMD_general_truncation_error_le sys i cert (derivTargetMD idx p) idx hbasis hinj
      hcomplete k

/-- **Multi-Dimensional Euclidean Moment Remainder Bound**:
`‖σ_p(k) - (i k)^{idx p}‖ ≤ (‖k‖₂^(N+1) / (N+1)!) · ∑_j |g^p(ξ_{ij})| ‖ξ_{ij}‖₂^(N+1) V_j`. -/
theorem fourierSymbolMD_truncation_error_euclid_le {ι : Type*} [Fintype ι] {m d N : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, sys.basis q ξ = multiMonomial (idx q) ξ)
    (hinj : Function.Injective idx)
    (hcomplete : ∀ α : Fin d → ℕ, multiDeg α ≤ N → ∃ q : Fin m, idx q = α)
    (p : Fin m) (hp : multiDeg (idx p) ≤ N) (k : Fin d → ℝ) :
    ‖fourierSymbolMD sys i cert (derivTargetMD idx p) k - exactMultiSymbol (idx p) k‖ ≤
      euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
          euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j := by
  refine (fourierSymbolMD_truncation_error_le sys i cert idx hbasis hinj hcomplete p hp k).trans ?_
  have hsum :
      ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
          |dotProduct k (bond sys i j)| ^ (N + 1) * sys.vol j ≤
        euclidNorm k ^ (N + 1) *
          ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
            euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcs : |dotProduct k (bond sys i j)| ^ (N + 1) ≤
        euclidNorm k ^ (N + 1) * euclidNorm (bond sys i j) ^ (N + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_euclidNorm k (bond sys i j)) (N + 1)
    have h1 : |pdFunction sys i cert (derivTargetMD idx p) j| *
        |dotProduct k (bond sys i j)| ^ (N + 1) * sys.vol j ≤
        |pdFunction sys i cert (derivTargetMD idx p) j| *
          (euclidNorm k ^ (N + 1) * euclidNorm (bond sys i j) ^ (N + 1)) * sys.vol j := by
      have hv := sys.vol_nonneg j
      gcongr
    refine h1.trans_eq ?_
    ring
  have hfac : 0 ≤ (1 : ℝ) / (Nat.factorial (N + 1) : ℝ) := by positivity
  calc
    1 / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
          |dotProduct k (bond sys i j)| ^ (N + 1) * sys.vol j
        ≤ 1 / (Nat.factorial (N + 1) : ℝ) *
            (euclidNorm k ^ (N + 1) *
              ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
                euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j) :=
          mul_le_mul_of_nonneg_left hsum hfac
    _ = euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
          ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
            euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j := by ring

/-- **Multi-Dimensional Explicit `O(δ^(N+1-|α|) ‖k‖₂^(N+1))` Symbol Remainder Bound**:
Given spherical horizon `δ > 0` (`‖ξ_{ij}‖₂ ≤ δ` on support) and `L¹` scaling bound
`δ^|α| ∑_j |g^α(ξ_{ij})| V_j ≤ C` (where `α = idx p`, `|α| ≤ N`),
`‖σ_α(k) - (i k)^α‖ ≤ (C / (N+1)!) · δ^(N + 1 - |α|) · ‖k‖₂^(N + 1)`. -/
theorem fourierSymbolMD_truncation_error_delta_le {ι : Type*} [Fintype ι] {m d N : ℕ}
    (sys : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate sys i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, sys.basis q ξ = multiMonomial (idx q) ξ)
    (hinj : Function.Injective idx)
    (hcomplete : ∀ α : Fin d → ℕ, multiDeg α ≤ N → ∃ q : Fin m, idx q = α)
    (p : Fin m) (hp : multiDeg (idx p) ≤ N) {δ C : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ j : ι, pdFunction sys i cert (derivTargetMD idx p) j ≠ 0 →
      euclidNorm (bond sys i j) ≤ δ)
    (hL1 : δ ^ multiDeg (idx p) *
      (∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| * sys.vol j) ≤ C)
    (k : Fin d → ℝ) :
    ‖fourierSymbolMD sys i cert (derivTargetMD idx p) k - exactMultiSymbol (idx p) k‖ ≤
      C / (Nat.factorial (N + 1) : ℝ) * δ ^ (N + 1 - multiDeg (idx p)) * euclidNorm k ^ (N + 1) := by
  refine (fourierSymbolMD_truncation_error_euclid_le sys i cert idx hbasis hinj hcomplete p hp k).trans ?_
  have hsum :
      ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
          euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j ≤
        δ ^ (N + 1) * ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| * sys.vol j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hg : pdFunction sys i cert (derivTargetMD idx p) j = 0
    · simp [hg]
    · have hb : euclidNorm (bond sys i j) ^ (N + 1) ≤ δ ^ (N + 1) :=
        pow_le_pow_left₀ (euclidNorm_nonneg _) (hsupp j hg) (N + 1)
      have h1 : |pdFunction sys i cert (derivTargetMD idx p) j| *
          euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j ≤
          |pdFunction sys i cert (derivTargetMD idx p) j| * δ ^ (N + 1) * sys.vol j := by
        have hv := sys.vol_nonneg j
        gcongr
      refine h1.trans_eq ?_
      ring
  have hpow : δ ^ (N + 1) = δ ^ (N + 1 - multiDeg (idx p)) * δ ^ multiDeg (idx p) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le hp)]
  have hfac1 : 0 ≤ euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
    have hk := euclidNorm_nonneg k
    positivity
  have hfac2 : 0 ≤ δ ^ (N + 1 - multiDeg (idx p)) * euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by
    have hk := euclidNorm_nonneg k
    positivity
  calc
    euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
        ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| *
          euclidNorm (bond sys i j) ^ (N + 1) * sys.vol j
        ≤ euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) *
            (δ ^ (N + 1) * ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| * sys.vol j) :=
          mul_le_mul_of_nonneg_left hsum hfac1
    _ = (δ ^ (N + 1 - multiDeg (idx p)) * euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) *
          (δ ^ multiDeg (idx p) * ∑ j : ι, |pdFunction sys i cert (derivTargetMD idx p) j| * sys.vol j) := by
          rw [hpow]; ring
    _ ≤ (δ ^ (N + 1 - multiDeg (idx p)) * euclidNorm k ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hL1 hfac2
    _ = C / (Nat.factorial (N + 1) : ℝ) * δ ^ (N + 1 - multiDeg (idx p)) * euclidNorm k ^ (N + 1) := by
          ring

/-! ### Part 6: Multi-Dimensional Self-Similar Horizon Rescaling -/

/-- Rescale a multi-dimensional reference PDDO system by horizon `δ` and volume factor `s ≥ 0`. -/
def scaledSystemMD {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (δ s : ℝ) (hs : 0 ≤ s) : PDDOSystem ι m (Fin d → ℝ) where
  pos := fun j => δ • ref.pos j
  vol := fun j => s * ref.vol j
  weight := ref.weight
  basis := ref.basis
  vol_nonneg := fun j => mul_nonneg hs (ref.vol_nonneg j)

theorem bond_scaledSystemMD {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (δ s : ℝ) (hs : 0 ≤ s) (i j : ι) :
    bond (scaledSystemMD ref δ s hs) i j = δ • bond ref i j := by
  unfold bond scaledSystemMD
  ext c
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Multi-dimensional shape matrix scaling law:
`(A_i^(δ))_{q,r} = s · δ^(|idx q| + |idx r|) · (A_i^ref)_{q,r}`. -/
theorem shapeMatrix_scaledSystemMD_apply {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, ref.basis q ξ = multiMonomial (idx q) ξ)
    (δ s : ℝ) (hs : 0 ≤ s) (q r : Fin m) :
    shapeMatrix (scaledSystemMD ref δ s hs) i q r =
      s * δ ^ multiDeg (idx q) * δ ^ multiDeg (idx r) * shapeMatrix ref i q r := by
  simp only [shapeMatrix_apply, bond_scaledSystemMD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [scaledSystemMD, hbasis, multiMonomial_smul]
  ring

/-- Constructive `ShapeMatrixCertificate` for the `δ`-rescaled multi-D system. -/
noncomputable def scaledShapeMatrixCertificateMD {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, ref.basis q ξ = multiMonomial (idx q) ξ)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) :
    ShapeMatrixCertificate (scaledSystemMD ref δ s hs.le) i where
  invMatrix := Matrix.of fun q r =>
    cert.invMatrix q r / (s * δ ^ multiDeg (idx q) * δ ^ multiDeg (idx r))
  left_inverse := by
    ext q r
    simp only [Matrix.mul_apply, Matrix.of_apply,
      shapeMatrix_scaledSystemMD_apply ref i idx hbasis δ s hs.le, Matrix.one_apply]
    have hmul : ∑ k : Fin m,
        cert.invMatrix q k / (s * δ ^ multiDeg (idx q) * δ ^ multiDeg (idx k)) *
          (s * δ ^ multiDeg (idx k) * δ ^ multiDeg (idx r) * shapeMatrix ref i k r) =
        (δ ^ multiDeg (idx r) / δ ^ multiDeg (idx q)) *
          (cert.invMatrix * shapeMatrix ref i) q r := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdk : δ ^ multiDeg (idx k) ≠ 0 := pow_ne_zero _ hδ
      have hdq : δ ^ multiDeg (idx q) ≠ 0 := pow_ne_zero _ hδ
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp [hs0, hdk, hdq]
    rw [hmul, cert.left_inverse, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hdq : δ ^ multiDeg (idx q) ≠ 0 := pow_ne_zero _ hδ
      simp [hdq]
    · simp
  right_inverse := by
    ext q r
    simp only [Matrix.mul_apply, Matrix.of_apply,
      shapeMatrix_scaledSystemMD_apply ref i idx hbasis δ s hs.le, Matrix.one_apply]
    have hmul : ∑ k : Fin m,
        (s * δ ^ multiDeg (idx q) * δ ^ multiDeg (idx k) * shapeMatrix ref i q k) *
          (cert.invMatrix k r / (s * δ ^ multiDeg (idx k) * δ ^ multiDeg (idx r))) =
        (δ ^ multiDeg (idx q) / δ ^ multiDeg (idx r)) *
          (shapeMatrix ref i * cert.invMatrix) q r := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdk : δ ^ multiDeg (idx k) ≠ 0 := pow_ne_zero _ hδ
      have hdr : δ ^ multiDeg (idx r) ≠ 0 := pow_ne_zero _ hδ
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp [hs0, hdk, hdr]
    rw [hmul, cert.right_inverse, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hdq : δ ^ multiDeg (idx q) ≠ 0 := pow_ne_zero _ hδ
      simp [hdq]
    · simp

/-- Exact PD-function scaling law in `d` dimensions:
`g^α_(δ)(ξ_{ij}) = (1 / (s · δ^|α|)) g^α_ref(η_{ij})`. -/
theorem pdFunction_scaledMD_eq {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, ref.basis q ξ = multiMonomial (idx q) ξ)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) (p : Fin m) (j : ι) :
    pdFunction (scaledSystemMD ref δ s hs.le) i
        (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs) (derivTargetMD idx p) j =
      pdFunction ref i cert (derivTargetMD idx p) j / (s * δ ^ multiDeg (idx p)) := by
  have hcoeff : ∀ q : Fin m,
      pddoCoeffs (scaledSystemMD ref δ s hs.le) i
        (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs) (derivTargetMD idx p) q =
        pddoCoeffs ref i cert (derivTargetMD idx p) q /
          (s * δ ^ multiDeg (idx q) * δ ^ multiDeg (idx p)) := by
    intro q
    unfold pddoCoeffs scaledShapeMatrixCertificateMD
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single p]
    · ring
    · intro r _ hrp; simp [derivTargetMD, hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro r _ hrp; simp [derivTargetMD, hrp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  unfold pdFunction basisVec
  simp only [dotProduct]
  have hterm :
      ∑ q : Fin m,
          pddoCoeffs (scaledSystemMD ref δ s hs.le) i
              (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs)
              (derivTargetMD idx p) q *
            (scaledSystemMD ref δ s hs.le).basis q (bond (scaledSystemMD ref δ s hs.le) i j) =
        (∑ q : Fin m,
          pddoCoeffs ref i cert (derivTargetMD idx p) q * ref.basis q (bond ref i j)) /
          (s * δ ^ multiDeg (idx p)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hcoeff q, bond_scaledSystemMD]
    simp only [scaledSystemMD, hbasis, multiMonomial_smul]
    have hdq : δ ^ multiDeg (idx q) ≠ 0 := pow_ne_zero _ hδ
    have hdp : δ ^ multiDeg (idx p) ≠ 0 := pow_ne_zero _ hδ
    have hs0 : s ≠ 0 := ne_of_gt hs
    field_simp [hs0, hdq, hdp]
  rw [hterm]
  simp only [scaledSystemMD]
  ring

/-- Exact volume-weighted PD-function scaling law in `d` dimensions:
`g^α_(δ)(ξ_{ij}) V_j^(δ) = δ^(-|α|) g^α_ref(η_{ij}) V_j^ref`. -/
theorem pdFunction_scaledMD_mul_vol {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, ref.basis q ξ = multiMonomial (idx q) ξ)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) (p : Fin m) (j : ι) :
    pdFunction (scaledSystemMD ref δ s hs.le) i
        (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs) (derivTargetMD idx p) j *
        (scaledSystemMD ref δ s hs.le).vol j =
      pdFunction ref i cert (derivTargetMD idx p) j * ref.vol j / δ ^ multiDeg (idx p) := by
  rw [pdFunction_scaledMD_eq ref i cert idx hbasis hδ hs p j]
  simp only [scaledSystemMD]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hdp : δ ^ multiDeg (idx p) ≠ 0 := pow_ne_zero _ hδ
  field_simp [hs0, hdp]

/-- Exact multi-dimensional Fourier symbol scaling law:
`σ_α^(δ)(k) = δ^(-|α|) σ_α^ref(δ k)`. -/
theorem fourierSymbolMD_scaledMD_eq {ι : Type*} [Fintype ι] {m d : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, ref.basis q ξ = multiMonomial (idx q) ξ)
    {δ s : ℝ} (hδ : δ ≠ 0) (hs : 0 < s) (p : Fin m) (k : Fin d → ℝ) :
    fourierSymbolMD (scaledSystemMD ref δ s hs.le) i
        (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs) (derivTargetMD idx p) k =
      ((δ ^ multiDeg (idx p) : ℝ) : ℂ)⁻¹ *
        fourierSymbolMD ref i cert (derivTargetMD idx p) (δ • k) := by
  unfold fourierSymbolMD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpd := pdFunction_scaledMD_mul_vol ref i cert idx hbasis hδ hs p j
  have hpdC := congr_arg (fun x : ℝ => (x : ℂ)) hpd
  simp only [Complex.ofReal_mul, Complex.ofReal_div] at hpdC
  have hdot : dotProduct k (bond (scaledSystemMD ref δ s hs.le) i j) =
      dotProduct (δ • k) (bond ref i j) := by
    rw [bond_scaledSystemMD, dotProduct_smul, smul_dotProduct]
  rw [hdot]
  calc
    (pdFunction (scaledSystemMD ref δ s hs.le) i
        (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs) (derivTargetMD idx p) j : ℂ) *
        Complex.exp (Complex.I * Complex.ofReal (dotProduct (δ • k) (bond ref i j))) *
        ((scaledSystemMD ref δ s hs.le).vol j : ℂ)
        = ((pdFunction (scaledSystemMD ref δ s hs.le) i
            (scaledShapeMatrixCertificateMD ref i cert idx hbasis hδ hs) (derivTargetMD idx p) j : ℂ) *
            ((scaledSystemMD ref δ s hs.le).vol j : ℂ)) *
            Complex.exp (Complex.I * Complex.ofReal (dotProduct (δ • k) (bond ref i j))) := by ring
    _ = ((pdFunction ref i cert (derivTargetMD idx p) j : ℂ) * (ref.vol j : ℂ) /
          ((δ ^ multiDeg (idx p) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * Complex.ofReal (dotProduct (δ • k) (bond ref i j))) := by rw [hpdC]
    _ = ((δ ^ multiDeg (idx p) : ℝ) : ℂ)⁻¹ *
          ((pdFunction ref i cert (derivTargetMD idx p) j : ℂ) *
            Complex.exp (Complex.I * Complex.ofReal (dotProduct (δ • k) (bond ref i j))) *
            (ref.vol j : ℂ)) := by
          rw [div_eq_mul_inv]
          ring

/-- **Multi-Dimensional Self-Similar Explicit `O(δ^(N+1-|α|) ‖k‖₂^(N+1))` Truncation Bound**:
For a unit-ball reference stencil (`‖η_{ij}‖₂ ≤ 1` on support) rescaled by `δ > 0`,
`‖σ_α^(δ)(k) - (i k)^α‖ ≤ (C_ref / (N+1)!) · δ^(N+1-|α|) · ‖k‖₂^(N+1)`,
where `C_ref = ∑_j |g^α_ref(η_{ij})| V_j^ref` is completely independent of `δ` and `s`. -/
theorem fourierSymbolMD_scaledMD_truncation_error_le {ι : Type*} [Fintype ι] {m d N : ℕ}
    (ref : PDDOSystem ι m (Fin d → ℝ)) (i : ι)
    (cert : ShapeMatrixCertificate ref i)
    (idx : Fin m → Fin d → ℕ)
    (hbasis : ∀ q : Fin m, ∀ ξ : Fin d → ℝ, ref.basis q ξ = multiMonomial (idx q) ξ)
    (hinj : Function.Injective idx)
    (hcomplete : ∀ α : Fin d → ℕ, multiDeg α ≤ N → ∃ q : Fin m, idx q = α)
    (p : Fin m) (hp : multiDeg (idx p) ≤ N) {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hunit : ∀ j : ι, pdFunction ref i cert (derivTargetMD idx p) j ≠ 0 →
      euclidNorm (bond ref i j) ≤ 1)
    (k : Fin d → ℝ) :
    ‖fourierSymbolMD (scaledSystemMD ref δ s hs.le) i
        (scaledShapeMatrixCertificateMD ref i cert idx hbasis (ne_of_gt hδ) hs)
        (derivTargetMD idx p) k - exactMultiSymbol (idx p) k‖ ≤
      (∑ j : ι, |pdFunction ref i cert (derivTargetMD idx p) j| * ref.vol j) /
        (Nat.factorial (N + 1) : ℝ) * δ ^ (N + 1 - multiDeg (idx p)) * euclidNorm k ^ (N + 1) := by
  let sysδ := scaledSystemMD ref δ s hs.le
  let certδ := scaledShapeMatrixCertificateMD ref i cert idx hbasis (ne_of_gt hδ) hs
  have hsupp : ∀ j : ι, pdFunction sysδ i certδ (derivTargetMD idx p) j ≠ 0 →
      euclidNorm (bond sysδ i j) ≤ δ := by
    intro j hj
    rw [bond_scaledSystemMD, euclidNorm_smul, abs_of_pos hδ]
    have hpd := pdFunction_scaledMD_eq ref i cert idx hbasis (ne_of_gt hδ) hs p j
    have href_ne : pdFunction ref i cert (derivTargetMD idx p) j ≠ 0 := by
      intro href0
      rw [href0, zero_div] at hpd
      exact hj hpd
    simpa using mul_le_mul_of_nonneg_left (hunit j href_ne) hδ.le
  have hL1 : δ ^ multiDeg (idx p) *
      (∑ j : ι, |pdFunction sysδ i certδ (derivTargetMD idx p) j| * sysδ.vol j) ≤
      ∑ j : ι, |pdFunction ref i cert (derivTargetMD idx p) j| * ref.vol j := by
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hpd := pdFunction_scaledMD_mul_vol ref i cert idx hbasis (ne_of_gt hδ) hs p j
    have h1 : |pdFunction sysδ i certδ (derivTargetMD idx p) j| * sysδ.vol j =
        |pdFunction sysδ i certδ (derivTargetMD idx p) j * sysδ.vol j| := by
      rw [abs_mul, abs_of_nonneg (sysδ.vol_nonneg j)]
    have h2 : |pdFunction ref i cert (derivTargetMD idx p) j| * ref.vol j =
        |pdFunction ref i cert (derivTargetMD idx p) j * ref.vol j| := by
      rw [abs_mul, abs_of_nonneg (ref.vol_nonneg j)]
    rw [h1, h2, hpd, abs_div, abs_of_pos (pow_pos hδ (multiDeg (idx p)))]
    have hdp : δ ^ multiDeg (idx p) ≠ 0 := pow_ne_zero _ (ne_of_gt hδ)
    field_simp [hdp]
  exact fourierSymbolMD_truncation_error_delta_le sysδ i certδ idx hbasis hinj hcomplete p hp hδ
    hsupp hL1 k

end FFTPDDO
end PeriLean
