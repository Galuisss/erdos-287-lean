import Erdos287.SpectralKernel.LowerBound

/-! The actual probability average `ds / (s log 2)` of the Bessel kernel. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Real

/-- The Bessel kernel averaged over a multiplicative interval of length two. -/
def logAverage (r u : ℝ) : ℝ := ∫ s in u..2 * u, K r (2 * π * s) / (s * log 2)

lemma continuousOn_scaled_K (r : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun s ↦ K r (2 * π * s)) (Icc u (2 * u)) := by
  apply (continuousOn_K r (a := 2 * π * u) (mul_pos (mul_pos (by norm_num) pi_pos) hu)).comp
    (by fun_prop)
  intro s hs
  exact mul_le_mul_of_nonneg_left hs.1 (by positivity)

lemma continuousOn_logAverage_integrand (r : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun s ↦ K r (2 * π * s) / (s * log 2)) (Icc u (2 * u)) := by
  apply (continuousOn_scaled_K r hu).div (by fun_prop)
  intro s hs
  exact mul_ne_zero (ne_of_gt (hu.trans_le hs.1)) (ne_of_gt (log_pos (by norm_num)))

/-- The logarithmic average is a convergent ordinary interval integral. -/
theorem integrable_logAverage (r : ℝ) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun s ↦ K r (2 * π * s) / (s * log 2)) volume u (2 * u) :=
  (continuousOn_logAverage_integrand r hu).intervalIntegrable_of_Icc (by linarith)

/-- The averaging measure has total mass one. -/
theorem logarithmic_mass {u : ℝ} (hu : 0 < u) :
    (∫ s in u..2 * u, 1 / (s * log 2)) = 1 := by
  simp_rw [div_mul_eq_div_div]
  rw [intervalIntegral.integral_div, integral_one_div_of_pos hu (by positivity)]
  have h : (2 * u) / u = 2 := by field_simp
  rw [h]
  exact div_self (ne_of_gt (log_pos (by norm_num)))

/-- The actual logarithmic average has the same lower bound as the full kernel. -/
theorem logAverage_lower_bound {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) :
    u ^ (-r) / 250 ≤ logAverage r u := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ (u ^ (-r) / 250) / (s * log 2))
      volume u (2 * u) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (a := u) (b := 2 * u) (by linarith)
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    exact mul_ne_zero (ne_of_gt (hu.trans_le hs.1)) (ne_of_gt (log_pos (by norm_num)))
  calc
    u ^ (-r) / 250 = ∫ s in u..2 * u, (u ^ (-r) / 250) / (s * log 2) := by
      simp_rw [div_eq_mul_one_div (u ^ (-r) / 250)]
      rw [intervalIntegral.integral_const_mul, logarithmic_mass hu, mul_one]
    _ ≤ logAverage r u := by
      apply intervalIntegral.integral_mono_on (by linarith) hint (integrable_logAverage r hu)
      intro s hs
      exact div_le_div_of_nonneg_right (K_lower_bound hr hr' hu hu' hs)
        (mul_nonneg (hu.le.trans hs.1) (log_nonneg (by norm_num)))

end
end Erdos287.SpectralKernel
