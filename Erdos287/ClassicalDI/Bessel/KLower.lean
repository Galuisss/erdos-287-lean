import Erdos287.SpectralKernel.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Real Erdos287.SpectralKernel

/-- The unit interval on which the small-argument kernel is bounded below. -/
def cutoff (u : ℝ) : ℝ := log (1 / (10 * u))

lemma cutoff_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100) : 0 ≤ cutoff u := by
  apply log_nonneg
  apply (le_div_iff₀ (by positivity : 0 < 10 * u)).mpr
  nlinarith

lemma exp_four_lt_sixty : exp (4 : ℝ) < 60 := by
  have h : exp (1 : ℝ) < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
  calc
    exp (4 : ℝ) = exp (1 : ℝ) ^ 4 := by rw [← exp_nat_mul]; norm_num
    _ < (2.72 : ℝ) ^ 4 := by gcongr
    _ < 60 := by norm_num

lemma exp_order_log_ten_le_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    exp (r * log 10) ≤ 2 := by
  have hl : log (10 : ℝ) ≤ 4 * log 2 := by
    calc
      log (10 : ℝ) ≤ log ((2 : ℝ) ^ 4) := log_le_log (by norm_num) (by norm_num)
      _ = 4 * log 2 := by rw [log_pow]; norm_num
  have hl' : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  calc
    exp (r * log 10) ≤ exp (log 2) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hl hr]
    _ = 2 := exp_log (by norm_num)

lemma exp_cutoff {u : ℝ} (hu : 0 < u) : exp (cutoff u) = 1 / (10 * u) :=
  exp_log (by positivity)

lemma exp_neg_cutoff {u : ℝ} (hu : 0 < u) : exp (-cutoff u) = 10 * u := by
  rw [exp_neg, exp_cutoff hu]
  field_simp

/-- The Bessel exponential has argument at most four throughout the unit truncation. -/
lemma argument_mul_cosh_le_four {u s t : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100)
    (hs : s ∈ Icc u (2 * u)) (ht : t ∈ Icc (cutoff u) (cutoff u + 1)) :
    2 * π * s * cosh t ≤ 4 := by
  have he : exp t ≤ 3 / (10 * u) := by
    calc
      exp t ≤ exp (cutoff u + 1) := exp_le_exp.mpr ht.2
      _ = 1 / (10 * u) * exp 1 := by rw [exp_add, exp_cutoff hu]
      _ ≤ 1 / (10 * u) * 3 := by gcongr; exact exp_one_lt_three.le
      _ = 3 / (10 * u) := by ring
  have he' : exp (-t) ≤ 10 * u := by
    calc
      exp (-t) ≤ exp (-cutoff u) := exp_le_exp.mpr (neg_le_neg ht.1)
      _ = 10 * u := exp_neg_cutoff hu
  have hc : cosh t ≤ (3 / (10 * u) + 10 * u) / 2 := by rw [cosh_eq]; linarith
  have hp : π ≤ 22 / 7 := by linarith [pi_lt_d4]
  have hs0 : 0 ≤ s := hu.le.trans hs.1
  have hx : 0 ≤ (3 / (10 * u) + 10 * u) / 2 := by positivity
  calc
    2 * π * s * cosh t ≤ 2 * (22 / 7) * (2 * u) * ((3 / (10 * u) + 10 * u) / 2) := by
      gcongr
      exact hs.2
    _ ≤ 4 := by
      field_simp
      nlinarith [sq_nonneg u]

lemma rpow_le_two_exp_cutoff {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) : u ^ (-r) ≤ 2 * exp (r * cutoff u) := by
  have hid : u ^ (-r) = exp (r * cutoff u) * exp (r * log 10) := by
    rw [rpow_def_of_pos hu, ← exp_add]
    congr 1
    unfold cutoff
    rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hu.ne']
    ring
  rw [hid]
  nlinarith [exp_order_log_ten_le_two hr hr', exp_pos (r * cutoff u)]

/-- A pointwise lower bound on the unit truncation of the integral representation. -/
theorem integrand_lower_bound {r u s t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u))
    (ht : t ∈ Icc (cutoff u) (cutoff u + 1)) :
    u ^ (-r) / 250 ≤ integrand r (2 * π * s) t := by
  have he : (1 : ℝ) / 60 ≤ exp (-(2 * π * s) * cosh t) := by
    have h := argument_mul_cosh_le_four hu hu' hs ht
    have h' : exp (-4 : ℝ) ≤ exp (-(2 * π * s) * cosh t) := exp_le_exp.mpr (by linarith)
    have h60 : (1 : ℝ) / 60 ≤ exp (-4 : ℝ) := by
      rw [exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) exp_four_lt_sixty.le
    exact h60.trans h'
  have hc : u ^ (-r) / 4 ≤ cosh (r * t) := by
    have hx := rpow_le_two_exp_cutoff hr hr' hu
    have hx' : exp (r * cutoff u) ≤ exp (r * t) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hr)
    rw [cosh_eq]
    nlinarith [exp_pos (-(r * t))]
  have hp : 0 ≤ u ^ (-r) := rpow_nonneg hu.le _
  unfold integrand
  have hh := mul_le_mul he hc (by positivity : 0 ≤ u ^ (-r) / 4) (exp_pos _).le
  nlinarith

/-- The unit truncation already supplies the required constant. -/
theorem truncated_integral_lower_bound {r u s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u)) :
    u ^ (-r) / 250 ≤
      ∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t := by
  calc
    u ^ (-r) / 250 = ∫ _t in cutoff u..cutoff u + 1, u ^ (-r) / 250 := by simp
    _ ≤ ∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((continuous_integrand _ _).intervalIntegrable _ _)
      exact fun t ht ↦ integrand_lower_bound hr hr' hu hu' hs ht

/-- Positivity and convergence compare the truncation with the full Bessel integral. -/
theorem truncated_integral_le_K {r u s : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100)
    (hs : s ∈ Icc u (2 * u)) :
    (∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t) ≤ K r (2 * π * s) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set
    (integrable_integrand r (mul_pos (mul_pos (by norm_num) pi_pos) (hu.trans_le hs.1)))
    (.of_forall fun t ↦ integrand_nonneg _ _ t)
  exact .of_forall fun t ht ↦ (cutoff_nonneg hu hu').trans ht.1

/-- The small positive-argument lower bound used for the exceptional spectrum. -/
theorem K_lower_bound {r u s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u)) :
    u ^ (-r) / 250 ≤ K r (2 * π * s) :=
  (truncated_integral_lower_bound hr hr' hu hu' hs).trans (truncated_integral_le_K hu hu' hs)

end
end Erdos287.ClassicalDI.Bessel
