import Erdos287.EulerFactors
import Erdos287.WeightedPrimes
import Erdos287.PreSieve
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform displacement of the low-prime coordinate factors from zero shift. -/

namespace Erdos287.EulerFactors

noncomputable section

open Complex Set

def logEulerPath (x : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  Complex.log (1 - x * Complex.exp (-(t : ℂ) * a))

def logEulerPathDerivative (x : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) * Complex.exp (-(t : ℂ) * a) * a /
    (1 - x * Complex.exp (-(t : ℂ) * a))

lemma path_exp_norm_le {a : ℂ} (ha : 0 ≤ a.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-(t : ℂ) * a)‖ ≤ 1 := by
  rw [Complex.norm_exp, show (-(t : ℂ) * a).re = -t * a.re by simp]
  simpa only [Real.exp_zero] using
    Real.exp_le_exp.mpr (show -t * a.re ≤ 0 by nlinarith)

lemma norm_path_argument_le {x : ℝ} (hx : 0 ≤ x) {a : ℂ} (ha : 0 ≤ a.re)
    {t : ℝ} (ht : 0 ≤ t) : ‖(x : ℂ) * Complex.exp (-(t : ℂ) * a)‖ ≤ x := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact mul_le_of_le_one_right hx (path_exp_norm_le ha ht)

lemma path_argument_mem_slitPlane {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {a : ℂ} (ha : 0 ≤ a.re) {t : ℝ} (ht : 0 ≤ t) :
    1 - (x : ℂ) * Complex.exp (-(t : ℂ) * a) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hn := norm_path_argument_le hx ha ht
  have hr := Complex.re_le_norm ((x : ℂ) * Complex.exp (-(t : ℂ) * a))
  simp only [sub_re, one_re]
  linarith

lemma hasDerivAt_logEulerPath {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {a : ℂ} (ha : 0 ≤ a.re) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (logEulerPath x a) (logEulerPathDerivative x a t) t := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      Complex.ofRealCLM.hasDerivAt (x := t)
  have hlin : HasDerivAt (fun t : ℝ => -(t : ℂ) * a) (-a) t := by
    simpa using hid.neg.mul_const a
  have h := ((hlin.cexp.const_mul (x : ℂ)).const_sub (1 : ℂ)).clog_real
    (path_argument_mem_slitPlane hx hx' ha ht)
  simpa only [logEulerPath, logEulerPathDerivative, mul_neg, neg_neg, mul_assoc] using! h

lemma norm_logEulerPathDerivative_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {a : ℂ} (ha : 0 ≤ a.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖logEulerPathDerivative x a t‖ ≤ 2 * x * ‖a‖ := by
  have hn := norm_path_argument_le hx ha ht
  have hlow := norm_sub_norm_le (1 : ℂ) ((x : ℂ) * Complex.exp (-(t : ℂ) * a))
  rw [norm_one] at hlow
  have hd : 1 / 2 ≤ ‖1 - (x : ℂ) * Complex.exp (-(t : ℂ) * a)‖ := by linarith
  unfold logEulerPathDerivative
  rw [norm_div, norm_mul]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - (x : ℂ) * Complex.exp (-(t : ℂ) * a)‖)).mpr
  have hnum := mul_le_mul_of_nonneg_right hn (norm_nonneg a)
  nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hx (norm_nonneg a))]

theorem logEulerPath_displacement {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {a : ℂ} (ha : 0 ≤ a.re) :
    ‖Complex.log (1 - x * Complex.exp (-a)) - Complex.log (1 - (x : ℂ))‖ ≤
      2 * x * ‖a‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := logEulerPath x a) (f' := logEulerPathDerivative x a)
    (fun t ht => (hasDerivAt_logEulerPath hx hx' ha ht.1).hasDerivWithinAt)
    (fun t ht => norm_logEulerPathDerivative_le hx hx' ha ht.1)
  simpa only [logEulerPath, ofReal_one, neg_one_mul, ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, mul_one] using h

theorem prime_log_freeze {p : ℝ} (hp : 2 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.log (1 - primePower p z / p) - Complex.log (1 - 1 / (p : ℂ))‖ ≤
      2 * ‖z‖ * Real.log p / p := by
  have hp0 : 0 < p := by linarith
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hx : 0 ≤ 1 / p := by positivity
  have hx' : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have ha : 0 ≤ ((Real.log p : ℂ) * z).re := by
    simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_nonneg hlp hz
  have h := logEulerPath_displacement hx hx' ha
  have heq : primePower p z = Complex.exp (-((Real.log p : ℂ) * z)) := by
    rw [primePower, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp0.ne'),
      ← Complex.ofReal_log hp0.le]
    congr 1
    ring
  rw [← heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlp] at h
  push_cast at h
  convert h using 1 <;> ring_nf

theorem coordinate_log_freeze {p : ℝ} (hp : 2 ≤ p) {z w : ℂ}
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖coordinateLog (1 / p) (primePower p z) (primePower p w) (primePower p (z + w)) -
      Complex.log (1 - 1 / (p : ℂ))‖ ≤
      4 * (‖z‖ + ‖w‖) * Real.log p / p := by
  have hmul (q : ℂ) : ((1 / p : ℝ) : ℂ) * q = q / p := by
    push_cast
    ring
  have heq : coordinateLog (1 / p) (primePower p z) (primePower p w) (primePower p (z + w)) -
      Complex.log (1 - 1 / (p : ℂ)) =
      (Complex.log (1 - primePower p z / p) - Complex.log (1 - 1 / (p : ℂ))) +
      (Complex.log (1 - primePower p w / p) - Complex.log (1 - 1 / (p : ℂ))) -
      (Complex.log (1 - primePower p (z + w) / p) - Complex.log (1 - 1 / (p : ℂ))) := by
    unfold coordinateLog
    simp_rw [hmul]
    ring
  rw [heq]
  have htri :
      ‖(Complex.log (1 - primePower p z / p) - Complex.log (1 - 1 / (p : ℂ))) +
        (Complex.log (1 - primePower p w / p) - Complex.log (1 - 1 / (p : ℂ))) -
        (Complex.log (1 - primePower p (z + w) / p) - Complex.log (1 - 1 / (p : ℂ)))‖ ≤
      ‖Complex.log (1 - primePower p z / p) - Complex.log (1 - 1 / (p : ℂ))‖ +
        ‖Complex.log (1 - primePower p w / p) - Complex.log (1 - 1 / (p : ℂ))‖ +
        ‖Complex.log (1 - primePower p (z + w) / p) - Complex.log (1 - 1 / (p : ℂ))‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply htri.trans
  have h1 := prime_log_freeze hp hz
  have h2 := prime_log_freeze hp hw
  have h3 := prime_log_freeze hp (show 0 ≤ (z + w).re by simpa only [add_re] using add_nonneg hz hw)
  have hL : 0 ≤ Real.log p / p := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hnorm := mul_le_mul_of_nonneg_right (norm_add_le z w) hL
  simp only [div_eq_mul_inv] at h1 h2 h3 hnorm ⊢
  nlinarith

theorem sum_coordinate_log_freeze (N : ℕ) (hN : 6 ≤ Real.log N) {z w : ℂ}
    (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖∑ p ∈ Nat.primesLE N,
      (coordinateLog (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w)) -
        Complex.log (1 - 1 / (p : ℂ)))‖ ≤ 8 * (‖z‖ + ‖w‖) * Real.log N := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N,
        ‖coordinateLog (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w)) -
          Complex.log (1 - 1 / (p : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Nat.primesLE N, 4 * (‖z‖ + ‖w‖) * Real.log p / p := by
      apply Finset.sum_le_sum
      intro p hp
      exact coordinate_log_freeze (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le) hz hw
    _ = 4 * (‖z‖ + ‖w‖) * (∑ p ∈ Nat.primesLE N, Real.log p / p) := by
      simp only [Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (WeightedPrimes.sum_log_div_prime_le_two_log N hN)
        (show 0 ≤ 4 * (‖z‖ + ‖w‖) by positivity)
      nlinarith

theorem preSieve_log_reciprocal_sum (U D : ℕ) (hU : 6 ≤ Real.log U) (hD : 0 < D) :
    (∑ p ∈ preSievePrimes U D, Real.log p / p) ≤ 2 * Real.log U + Real.log D := by
  have hsum := Finset.sum_union_inter (s₁ := Nat.primesLE U) (s₂ := D.primeFactors)
    (f := fun p => Real.log p / p)
  have hnonneg : 0 ≤ ∑ p ∈ Nat.primesLE U ∩ D.primeFactors, Real.log p / p := by
    apply Finset.sum_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1).one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (by positivity)
  unfold preSievePrimes
  linarith [WeightedPrimes.sum_log_div_prime_le_two_log U hU,
    WeightedPrimes.sum_log_div_primeFactors_le D hD]

/-- All primes removed by the concrete pre-sieve, including the template's bad primes. -/
theorem sum_preSieve_coordinate_log_freeze (U D : ℕ) (hU : 6 ≤ Real.log U) (hD : 0 < D)
    {z w : ℂ} (hz : 0 ≤ z.re) (hw : 0 ≤ w.re) :
    ‖∑ p ∈ preSievePrimes U D,
      (coordinateLog (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w)) -
        Complex.log (1 - 1 / (p : ℂ)))‖ ≤
      4 * (‖z‖ + ‖w‖) * (2 * Real.log U + Real.log D) := by
  calc
    _ ≤ ∑ p ∈ preSievePrimes U D,
        ‖coordinateLog (1 / (p : ℝ)) (primePower p z) (primePower p w) (primePower p (z + w)) -
          Complex.log (1 - 1 / (p : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ preSievePrimes U D, 4 * (‖z‖ + ‖w‖) * Real.log p / p := by
      apply Finset.sum_le_sum
      intro p hp
      exact coordinate_log_freeze (by exact_mod_cast (prime_of_mem_preSievePrimes hp).two_le) hz hw
    _ = 4 * (‖z‖ + ‖w‖) * (∑ p ∈ preSievePrimes U D, Real.log p / p) := by
      simp only [Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (preSieve_log_reciprocal_sum U D hU hD) (by positivity)

end

end Erdos287.EulerFactors
