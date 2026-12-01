import Erdos287.ClassicalDI.Bessel.KUpper

/-! The source's exceptional opposite-sign bound from the genuine K integral. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselOrder Erdos287.BesselTransform MeasureTheory Set
open scoped Topology

lemma realK_abs_order (r x : ℝ) : SpectralKernel.K |r| x = SpectralKernel.K r x := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr]
    simp [SpectralKernel.K, SpectralKernel.integrand, neg_mul, Real.cosh_neg]

lemma norm_K_small_upper {ν : ℂ} {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hν : |ν.re| ≤ 1 / 2) :
    ‖K ν x‖ ≤ (Real.log (2 / x) + 2) * (2 / x) ^ |ν.re| := by
  calc
    _ ≤ SpectralKernel.K ν.re x := norm_K_le_realK ν hx
    _ = SpectralKernel.K |ν.re| x := (realK_abs_order _ _).symm
    _ ≤ _ := realK_small_upper hx hx' (abs_nonneg _) hν

lemma norm_four_div_pi : ‖(4 / Real.pi : ℂ)‖ ≤ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  apply (div_le_iff₀ Real.pi_pos).mpr
  nlinarith [Real.pi_gt_three]

lemma norm_oppositeSignKernel_exceptional_le {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      2 * (Real.log (2 / x) + 2) * (2 / x) ^ (2 * r) := by
  have hν : |(2 * Complex.I * ((r : ℂ) * Complex.I)).re| = 2 * r := by
    simp [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_nonneg hr]
  have hK := norm_K_small_upper hx hx' (ν := 2 * Complex.I * ((r : ℂ) * Complex.I))
    (by rw [hν]; linarith)
  rw [hν] at hK
  have hcosh : ‖Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))‖ ≤ 1 := by
    have h := norm_cosh_le_real_cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I))
    simpa [Complex.mul_re, Complex.mul_im] using h
  rw [oppositeSignKernel, norm_mul, norm_mul]
  calc
    _ ≤ (2 : ℝ) * 1 * ((Real.log (2 / x) + 2) * (2 / x) ^ (2 * r)) :=
      mul_le_mul (mul_le_mul norm_four_div_pi hcosh (norm_nonneg _) (by norm_num)) hK
        (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma norm_oppositeSignKernel_exceptional_support_le {x Y r : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hp := power_argument_support_upper hx (by linarith) hlo hr.le hr'
  have hLn : 0 ≤ Real.log (2 / x) + 2 := by
    have h : 0 ≤ Real.log (2 / x) := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
    linarith
  calc
    _ ≤ 2 * (Real.log (2 / x) + 2) * (2 / x) ^ (2 * r) := norm_oppositeSignKernel_exceptional_le hx hx' hr.le hr'
    _ ≤ 2 * (12 * (1 + Real.log (2 * Y))) * (Real.exp 12 * Y ^ (2 * r)) := by gcongr
    _ = (24 * Real.exp 12) * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by ring
    _ ≤ _ := by
      have hc : (24 : ℝ) * Real.exp 12 ≤ Real.exp 200 := by
        nlinarith [exceptional_numeric_constant, Real.exp_pos 12]
      gcongr

lemma oppositeSignTransform_norm_le {Y : ℝ} (g : LogTest Y) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖oppositeSignKernel t (Real.exp u)‖ ≤ C) :
    ‖oppositeSignTransform g.physical t‖ ≤ C * derivativeBudget g := by
  rw [oppositeSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC

/-- The source's complete exceptional opposite-sign upper bound for actual K and complex tests. -/
theorem oppositeSignTransform_exceptional_upper {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖oppositeSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Y ^ (2 * r) := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := oppositeSignTransform_norm_le g ((r : ℂ) * Complex.I)
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r)) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_oppositeSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hr hr'

end
end Erdos287.ClassicalDI.Bessel
