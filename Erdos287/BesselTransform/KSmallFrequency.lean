import Erdos287.BesselTransform.KExceptional

/-! The full small real-frequency opposite-sign bound from the actual K integral. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder

lemma norm_oppositeSignKernel_smallFrequency_le {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (ht : |t| ≤ 1) :
    ‖oppositeSignKernel t x‖ ≤ 2 * Real.exp 4 * (Real.log (2 / x) + 2) := by
  have hν : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hK := norm_K_small_upper hx hx' (ν := 2 * Complex.I * (t : ℂ)) (by rw [hν]; norm_num)
  simp only [hν, abs_zero, Real.rpow_zero, mul_one] at hK
  have hc : ‖Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ ≤ Real.exp 4 := by
    have h := norm_cosh_le_real_cosh ((Real.pi : ℂ) * (t : ℂ))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    calc
      _ ≤ Real.cosh (Real.pi * t) := h
      _ = Real.cosh |Real.pi * t| := (Real.cosh_abs _).symm
      _ ≤ Real.exp |Real.pi * t| := SpectralKernel.cosh_le_exp_of_nonneg (abs_nonneg _)
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_lt_four, abs_nonneg t])
  rw [oppositeSignKernel, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul norm_four_div_pi hc (norm_nonneg _) (by norm_num)) hK
    (norm_nonneg _) (by positivity)

lemma k_smallFrequency_numeric_constant : (384 : ℝ) * Real.exp 4 ≤ Real.exp 200 := by
  have he : (384 : ℝ) ≤ Real.exp 196 := by
    have h := Real.add_one_le_exp (98 : ℝ)
    rw [show (196 : ℝ) = 98 + 98 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 196 * Real.exp 4 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

lemma norm_oppositeSignKernel_smallFrequency_support_le {x Y t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (ht : |t| ≤ 1) :
    ‖oppositeSignKernel t x‖ ≤ Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hK := norm_oppositeSignKernel_smallFrequency_le hx hx' ht
  have hK' : ‖oppositeSignKernel t x‖ ≤ 24 * Real.exp 4 * (1 + Real.log (2 * Y)) := by
    have hm := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2 * Real.exp 4 by positivity)
    nlinarith
  have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
    convert pow_le_pow_left₀ (show 0 ≤ 1 + |t| by positivity) (show 1 + |t| ≤ 2 by linarith) 4 using 1 <;> norm_num
  apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
  have hm := mul_le_mul hK' hden (by positivity) (show 0 ≤ 24 * Real.exp 4 * (1 + Real.log (2 * Y)) by positivity)
  have hc := mul_le_mul_of_nonneg_right k_smallFrequency_numeric_constant (show 0 ≤ 1 + Real.log (2 * Y) by positivity)
  nlinarith

/-- The actual opposite-sign transform throughout `|t| ≤ 1`, for complex test profiles. -/
theorem oppositeSignTransform_smallFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : |t| ≤ 1) :
    ‖oppositeSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := oppositeSignTransform_norm_le g t
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_oppositeSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1 ht

end
end Erdos287.BesselTransform
