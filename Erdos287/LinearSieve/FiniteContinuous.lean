import Erdos287.LinearSieve.ContinuousUpperSmooth
import Erdos287.LinearSieve.FiniteBuchstab

open Set MeasureTheory

namespace Erdos287.LinearSieve

theorem integral_shift_lowerContinuousError (s b : ℝ) (hs : 3 < s) (hsb : s ≤ b) :
    (∫ t in s..b, lowerContinuousError (t - 1)) =
      s * upperContinuousError s - b * upperContinuousError b := by
  have hc : ContinuousOn (fun t => lowerContinuousError (t - 1)) (Icc s b) :=
    continuousOn_lowerContinuousError.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change 2 ≤ t - 1; linarith [ht.1])
  have hi : IntervalIntegrable (fun t => lowerContinuousError (t - 1)) volume s b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsb] using hc
  have hf : ContinuousOn (fun t => t * upperContinuousError t) (Icc s b) :=
    continuousOn_id.mul (continuousOn_upperContinuousError.mono
      (fun t ht => by change 1 < t; linarith [ht.1]))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hf
    (fun t ht => hasDerivAt_mul_upperContinuousError t (by linarith [ht.1])) hi.neg
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem integral_shift_upperContinuousError (s b : ℝ) (hs : 2 < s) (hsb : s ≤ b) :
    (∫ t in s..b, upperContinuousError (t - 1)) =
      s * lowerContinuousError s - b * lowerContinuousError b := by
  have hc : ContinuousOn (fun t => upperContinuousError (t - 1)) (Icc s b) :=
    continuousOn_upperContinuousError.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change 1 < t - 1; linarith [ht.1])
  have hi : IntervalIntegrable (fun t => upperContinuousError (t - 1)) volume s b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsb] using hc
  have hf : ContinuousOn (fun t => t * lowerContinuousError t) (Icc s b) :=
    continuousOn_id.mul (continuousOn_lowerContinuousError.mono
      (fun t ht => by change 2 ≤ t; linarith [ht.1]))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hf
    (fun t ht => hasDerivAt_mul_lowerContinuousError t (by linarith [ht.1])) hi.neg
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- The actual lower error is an admissible integral kernel for the
upper recursion, with an explicit nonnegative tail discarded. -/
theorem parameter_integral_shift_lowerContinuousError_le (s b : ℝ)
    (hs : 3 < s) (hsb : s ≤ b) :
    (1 / s) * (∫ t in Ioc s b, lowerContinuousError (t - 1)) ≤ upperContinuousError s := by
  rw [← intervalIntegral.integral_of_le hsb, integral_shift_lowerContinuousError s b hs hsb]
  have hn := mul_nonneg (show 0 ≤ b by linarith)
    (upperContinuousError_bounds b (by linarith)).1
  have hs0 : 0 < s := by linarith
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hs0]
  nlinarith

theorem parameter_integral_shift_upperContinuousError_le (s b : ℝ)
    (hs : 2 < s) (hsb : s ≤ b) :
    (1 / s) * (∫ t in Ioc s b, upperContinuousError (t - 1)) ≤ lowerContinuousError s := by
  rw [← intervalIntegral.integral_of_le hsb, integral_shift_upperContinuousError s b hs hsb]
  have hn := mul_nonneg (show 0 ≤ b by linarith)
    (lowerContinuousError_bounds b (by linarith)).1
  have hs0 : 0 < s := by linarith
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hs0]
  nlinarith


theorem hasDerivAt_shift_upperContinuousError (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun t => upperContinuousError (t - 1))
      (deriv upperContinuousError (s - 1)) s := by
  have h := (hasDerivAt_upperContinuousError_all (s - 1) (by linarith)).differentiableAt.hasDerivAt
  convert! h.comp s ((hasDerivAt_id s).sub_const 1) using 1
  simp only [mul_one]

theorem hasDerivAt_shift_lowerContinuousError (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun t => lowerContinuousError (t - 1))
      (deriv lowerContinuousError (s - 1)) s := by
  have h := (hasDerivAt_lowerContinuousError (s - 1) (by linarith)).differentiableAt.hasDerivAt
  convert! h.comp s ((hasDerivAt_id s).sub_const 1) using 1
  simp only [mul_one]

theorem continuousOn_deriv_shift_upperContinuousError :
    ContinuousOn (deriv (fun t => upperContinuousError (t - 1))) (Ioi 2) := by
  have hc := continuousOn_deriv_upperContinuousError_all.comp
    (continuousOn_id.sub continuousOn_const)
    (show MapsTo (fun s : ℝ => s - 1) (Ioi 2) (Ioi 1) from
      fun s hs => by change 1 < s - 1; linarith [show 2 < s from hs])
  apply hc.congr
  intro s hs
  exact (hasDerivAt_shift_upperContinuousError s hs).deriv

theorem continuousOn_deriv_shift_lowerContinuousError :
    ContinuousOn (deriv (fun t => lowerContinuousError (t - 1))) (Ioi 3) := by
  have hc := continuousOn_deriv_lowerContinuousError.comp
    (continuousOn_id.sub continuousOn_const)
    (show MapsTo (fun s : ℝ => s - 1) (Ioi 3) (Ioi 2) from
      fun s hs => by change 2 < s - 1; linarith [show 3 < s from hs])
  apply hc.congr
  intro s hs
  exact (hasDerivAt_shift_lowerContinuousError s hs).deriv

/-- The continuous error functions themselves control the prime-weighted
Buchstab sums. The stated open parameter ranges keep the weights smooth;
no abstract envelope regularity or integral bound is assumed. -/
theorem weighted_buchstab_continuous_errors_bound_generic (D w : ℝ) (z : ℕ)
    (hD : 1 < D) (hw : 2 ≤ w) (hlog : 160 ≤ Real.log (⌊w⌋₊ : ℝ)) (hwz : w ≤ z) :
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (3 < sieveParameter D z →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z, lowerContinuousError (sieveParameter D p - 1) *
          buchstabCoefficient P z p) ≤ upperContinuousError (sieveParameter D z) +
            4096 * lowerContinuousError (sieveParameter D z - 1) / Real.log w) ∧
      (2 < sieveParameter D z →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z, upperContinuousError (sieveParameter D p - 1) *
          buchstabCoefficient P z p) ≤ lowerContinuousError (sieveParameter D z) +
            4096 * upperContinuousError (sieveParameter D z - 1) / Real.log w) := by
  intro P hP hodd
  have hb := weighted_buchstab_parameter_bound_generic P hP hodd D w z hD hw hlog hwz
  have hsw : sieveParameter D z ≤ sieveParameter D w :=
    sieveParameter_antitone hD (by change 1 < w; linarith)
      (by change 1 < (z : ℝ); linarith) hwz
  constructor
  · intro hs
    have hsub : Set.Icc (sieveParameter D z) (sieveParameter D w) ⊆ Ioi 3 :=
      fun s ht => hs.trans_le ht.1
    have h := hb (fun s => lowerContinuousError (s - 1))
      (fun s ht => (hasDerivAt_shift_lowerContinuousError s (hsub ht)).differentiableAt)
      (continuousOn_deriv_shift_lowerContinuousError.mono hsub)
      (fun s ht => (lowerContinuousError_bounds (s - 1) (by
        have hst := hsub ht; change 3 < s at hst; linarith)).1)
      (fun s ht => by
        rw [(hasDerivAt_shift_lowerContinuousError s (hsub ht)).deriv]
        apply deriv_lowerContinuousError_nonpos
        have hst := hsub ht; change 3 < s at hst; linarith)
      (antitoneOn_mul_shift_lowerContinuousError.mono (fun s ht => by
        change 3 ≤ s
        exact le_of_lt (hsub ht)))
    have hi := parameter_integral_shift_lowerContinuousError_le _ _ hs hsw
    exact h.trans (_root_.add_le_add hi le_rfl)
  · intro hs
    have hsub : Set.Icc (sieveParameter D z) (sieveParameter D w) ⊆ Ioi 2 :=
      fun s ht => hs.trans_le ht.1
    have h := hb (fun s => upperContinuousError (s - 1))
      (fun s ht => (hasDerivAt_shift_upperContinuousError s (hsub ht)).differentiableAt)
      (continuousOn_deriv_shift_upperContinuousError.mono hsub)
      (fun s ht => (upperContinuousError_bounds (s - 1) (by
        have hst := hsub ht; change 2 < s at hst; linarith)).1)
      (fun s ht => by
        rw [(hasDerivAt_shift_upperContinuousError s (hsub ht)).deriv]
        apply deriv_upperContinuousError_nonpos_all
        have hst := hsub ht; change 2 < s at hst; linarith)
      (antitoneOn_mul_shift_upperContinuousError.mono (fun s ht => by
        change 2 < s
        exact hsub ht))
    have hi := parameter_integral_shift_upperContinuousError_le _ _ hs hsw
    exact h.trans (_root_.add_le_add hi le_rfl)


end Erdos287.LinearSieve
