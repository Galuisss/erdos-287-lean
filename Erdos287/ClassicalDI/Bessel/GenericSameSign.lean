import Erdos287.ClassicalDI.Bessel.SameSignKernel

/-! The source's explicit exceptional same-sign transform upper bound. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselOrder Erdos287.BesselTransform MeasureTheory Set
open scoped Topology

lemma log_argument_support_upper {x Y : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hlo : Real.exp (-10) ≤ Y * x) :
    Real.log (2 / x) + 4 ≤ Real.log (2 * Y) + 14 := by
  have h := Real.log_le_log (Real.exp_pos (-10)) hlo
  rw [Real.log_exp, Real.log_mul hY.ne' hx.ne'] at h
  rw [Real.log_div (by norm_num) hx.ne', Real.log_mul (by norm_num) hY.ne']
  linarith

lemma power_argument_support_upper {x Y r : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) ≤ Real.exp 12 * Y ^ (2 * r) := by
  have hm := mul_le_mul_of_nonneg_right hlo (Real.exp_pos 10).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero 10)] at hm
  have he : 2 * Real.exp 10 ≤ Real.exp 12 := by
    rw [show (12 : ℝ) = 2 + 10 by norm_num, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hb : 2 / x ≤ Real.exp 12 * Y := by
    apply (div_le_iff₀ hx).mpr
    have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ Y * x by positivity)
    nlinarith
  calc
    (2 / x) ^ (2 * r) ≤ (Real.exp 12 * Y) ^ (2 * r) :=
      Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ = Real.exp (12 * (2 * r)) * Y ^ (2 * r) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hY.le, ← Real.exp_mul]
    _ ≤ _ := by
      gcongr
      linarith

lemma exceptional_numeric_constant : (1008 : ℝ) * Real.exp 12 ≤ Real.exp 200 := by
  have he : (1008 : ℝ) ≤ Real.exp 100 := by
    have h := Real.add_one_le_exp (50 : ℝ)
    rw [show (100 : ℝ) = 50 + 50 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 100 * Real.exp 12 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp 112 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

/-- A uniform bound for the actual native kernel on the exact source support window. -/
theorem norm_sameSignKernel_exceptional_support_le {x Y r : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hYlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL' : Real.log (2 / x) + 4 ≤ 14 * (1 + Real.log (2 * Y)) := by linarith
  have hp := power_argument_support_upper hx (by linarith) hlo hr.le hr'
  calc
    _ ≤ 72 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) :=
      norm_sameSignKernel_exceptional_le hx hx' hr hr'
    _ ≤ 72 * (Real.exp 12 * Y ^ (2 * r)) * (14 * (1 + Real.log (2 * Y))) := by
      have hLn : 0 ≤ Real.log (2 / x) + 4 := by
        rw [Real.log_div (by norm_num) hx.ne']
        have h := log_argument_le_neg_four hx hx'
        rw [Real.log_div hx.ne' (by norm_num)] at h
        linarith
      gcongr
    _ = (1008 * Real.exp 12) * (1 + Real.log (2 * Y)) * Y ^ (2 * r) := by ring
    _ ≤ _ := by gcongr; exact exceptional_numeric_constant

/-- The exact DI transform with the full source constant and the concrete derivative budget. -/
theorem sameSignTransform_exceptional_upper {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignTransform g.physical ((r : ℂ) * Complex.I)‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Y ^ (2 * r) := by
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (2 * r)
  have hC : 0 ≤ C := by
    have h := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
    dsimp [C]
    positivity
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · have hw := g.window u hu
        have hk := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hr hr'
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g :=
      mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.ClassicalDI.Bessel
