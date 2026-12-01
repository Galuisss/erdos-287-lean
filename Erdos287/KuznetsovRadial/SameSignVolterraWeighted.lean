import Erdos287.KuznetsovRadial.SameSignVolterraSourceBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The actual inverse source has the positive Mellin integrability needed below K order one. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem integrable_sameSignVolterraQuotient_rpow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraQuotientSchwartz g hY x‖ * x ^ (-β)) (Ioi 0) := by
  let F := sameSignVolterraQuotientSchwartz g hY
  have hm : AEStronglyMeasurable (fun x : ℝ => ‖F x‖ * x ^ (-β)) :=
    (F.continuous.norm.measurable.mul (measurable_id.pow_const (-β))).aestronglyMeasurable
  have hi0 : IntegrableOn (fun x : ℝ => ‖F x‖ * x ^ (-β)) (Ioo 0 1) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (-β)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr (by linarith)
    apply (hp.const_mul (SchwartzMap.seminorm ℂ 0 0 F)).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.1.le _))]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ F x) (Real.rpow_nonneg hx.1.le _)
  have hi1 : IntegrableOn (fun x : ℝ => ‖F x‖ * x ^ (-β)) (Ici 1) := by
    have hF : Integrable (fun x : ℝ => ‖F x‖) (volume : Measure ℝ) := F.integrable.norm
    apply hF.integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    change 1 ≤ x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  have hs : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact lt_of_lt_of_le zero_lt_one (show 1 ≤ x from hx)
    · intro hx
      rcases lt_or_ge x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hs]
  exact hi0.union hi1

/-- Weighted K-source integrability at both physical endpoints, with a strict order margin. -/
theorem integrable_sameSignVolterraSource_div_rpow {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    IntegrableOn (fun x : ℝ => ‖sameSignVolterraSource g hY x / (x : ℂ)‖ * x ^ (-β)) (Ioi 0) := by
  apply (integrable_sameSignVolterraQuotient_rpow g hY hβ0 hβ).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [sameSignVolterraSource_eq_mul_quotient, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end

end Erdos287.KuznetsovRadial
