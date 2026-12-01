import Erdos287.KuznetsovRadial.SameSignCutoffEulerBudget

/-! Uniform whole-real-line spectral decay for the actual truncated inverse sources. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem norm_oppositeLogIntegral_cutoffMellinSource_le (F : SchwartzMap ℝ ℂ) {R : ℝ}
    (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeLogIntegral (cutoffMellinSource F R) t‖ ≤
      (1024 * Real.exp Real.pi * cutoffWeightedKBudget F) / (1 + |t|) ^ 4 := by
  apply (oppositeLogIntegral_weighted_decay (cutoffMellinSource_contDiff F R)
    (cutoffMellinSource_hasCompactSupport F (zero_lt_one.trans_le hR).ne') t).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (cutoff_weighted_K_budget F hR) (by positivity)

lemma oppositeSignTransform_cutoffVolterraSource_eq_log {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R t : ℝ) :
    oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ) =
      oppositeLogIntegral (cutoffMellinSource (sameSignVolterraQuotientSchwartz g hY) R) t := by
  have hs := integral_comp_exp (fun x : ℝ => BesselTransform.K (2 * Complex.I * (t : ℂ)) x *
    (cutoffVolterraSource g hY R x / (x : ℂ)))
  rw [oppositeSignTransform, ← hs, ← integral_const_mul]
  unfold oppositeLogIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [cutoffVolterraSource_exp_eq_mellin]
  simp only [oppositeSignKernel, Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne']
  <;> ring

/-- The actual cutoff inverse source has one fourth-order normalized K decay budget for every R≥1. -/
theorem norm_oppositeSignTransform_cutoffVolterraSource_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖oppositeSignTransform (cutoffVolterraSource g hY R) (t : ℂ)‖ ≤
      (1024 * Real.exp Real.pi * cutoffWeightedKBudget (sameSignVolterraQuotientSchwartz g hY)) /
        (1 + |t|) ^ 4 := by
  rw [oppositeSignTransform_cutoffVolterraSource_eq_log]
  exact norm_oppositeLogIntegral_cutoffMellinSource_le _ hR t

end

end Erdos287.KuznetsovRadial
