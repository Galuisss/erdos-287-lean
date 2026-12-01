import Erdos287.KuznetsovRadial.SameSignVolterraWeighted

/-! Actual smooth positive-height truncations of the native Schwartz inverse source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ContDiff

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def physicalLogCutoff (R x : ℝ) : ℂ :=
  if 0 < x then watsonCutoff (Real.log x / R) else 0

lemma norm_physicalLogCutoff_le_one (R x : ℝ) : ‖physicalLogCutoff R x‖ ≤ 1 := by
  by_cases hx : 0 < x
  · simp only [physicalLogCutoff, if_pos hx]
    exact watsonCutoff_norm_le_one _
  · simp only [physicalLogCutoff, if_neg hx, norm_zero]
    norm_num

lemma physicalLogCutoff_support {R x : ℝ} (hR : 0 < R) (hx : physicalLogCutoff R x ≠ 0) :
    Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) := by
  have hxp : 0 < x := by
    by_contra hn
    exact hx (by simp only [physicalLogCutoff, if_neg hn])
  have hχ : watsonCutoff (Real.log x / R) ≠ 0 := by
    simpa only [physicalLogCutoff, if_pos hxp] using hx
  have hs := watsonCutoff_support hχ
  have hl : -2 * R ≤ Real.log x := (le_div_iff₀ hR).mp hs.1
  have hu : Real.log x ≤ 2 * R := (div_le_iff₀ hR).mp hs.2
  constructor
  · exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hxp)
  · rw [← Real.exp_log hxp]
    exact Real.exp_le_exp.mpr hu

theorem physicalLogCutoff_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (physicalLogCutoff R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : physicalLogCutoff R =ᶠ[𝓝 x] fun y : ℝ => watsonCutoff (Real.log y / R) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact if_pos hy
    exact (watsonCutoff_contDiff.contDiffAt.comp x
      ((Real.contDiffAt_log.mpr hx.ne').div_const R)).congr_of_eventuallyEq he
  · have hxl : x < Real.exp (-2 * R) := (not_lt.mp hx).trans_lt (Real.exp_pos _)
    have he : physicalLogCutoff R =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hxl] with y hy
      change physicalLogCutoff R y = 0
      by_contra hn
      exact not_le_of_gt hy (physicalLogCutoff_support hR hn).1
    exact contDiffAt_const.congr_of_eventuallyEq he

lemma physicalLogCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (physicalLogCutoff R) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ hx => physicalLogCutoff_support hR hx)

theorem physicalLogCutoff_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => physicalLogCutoff R x) atTop (𝓝 1) := by
  have harg : Tendsto (fun R : ℝ => Real.log x / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := watsonCutoff_contDiff.continuous.continuousAt.tendsto.comp harg
  simpa only [physicalLogCutoff, if_pos hx, watsonCutoff_zero, Function.comp_def] using hh

def cutoffVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R x : ℝ) : ℂ :=
  physicalLogCutoff R x * sameSignVolterraSource g hY x

theorem cutoffVolterraSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (cutoffVolterraSource g hY R) :=
  (physicalLogCutoff_contDiff hR).mul (sameSignVolterraSource_contDiff g hY)

lemma cutoffVolterraSource_support {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {R x : ℝ} (hR : 0 < R) (hx : cutoffVolterraSource g hY R x ≠ 0) :
    Real.exp (-2 * R) ≤ x ∧ x ≤ Real.exp (2 * R) :=
  physicalLogCutoff_support hR (mul_ne_zero_iff.mp hx).1

lemma norm_cutoffVolterraSource_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (R x : ℝ) :
    ‖cutoffVolterraSource g hY R x‖ ≤ ‖sameSignVolterraSource g hY x‖ := by
  rw [cutoffVolterraSource, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_physicalLogCutoff_le_one R x)

theorem cutoffVolterraSource_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => cutoffVolterraSource g hY R x) atTop (𝓝 (sameSignVolterraSource g hY x)) := by
  simpa only [one_mul, cutoffVolterraSource] using
    (physicalLogCutoff_tendsto hx).mul_const (sameSignVolterraSource g hY x)

/-- Every actual positive Mellin norm below order one converges under the concrete cutoff. -/
theorem integral_cutoffVolterraSource_div_rpow_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in Ioi 0,
      ‖cutoffVolterraSource g hY R x / (x : ℂ)‖ * x ^ (-β)) atTop
        (𝓝 (∫ x : ℝ in Ioi 0, ‖sameSignVolterraSource g hY x / (x : ℂ)‖ * x ^ (-β))) := by
  have hi := integrable_sameSignVolterraSource_div_rpow g hY hβ0 hβ
  have hm (R : ℝ) : AEStronglyMeasurable
      (fun x : ℝ => ‖cutoffVolterraSource g hY R x / (x : ℂ)‖ * x ^ (-β)) (volume.restrict (Ioi 0)) := by
    have hχ : Measurable (physicalLogCutoff R) := by
      unfold physicalLogCutoff
      exact Measurable.ite measurableSet_Ioi
        (watsonCutoff_contDiff.continuous.measurable.comp (Real.measurable_log.div_const R)) measurable_const
    exact ((hχ.mul (sameSignVolterraSource_contDiff g hY).continuous.measurable).div
      Complex.continuous_ofReal.measurable).norm.mul (measurable_id.pow_const (-β)) |>.aestronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => ‖sameSignVolterraSource g hY x / (x : ℂ)‖ * x ^ (-β))
    (Eventually.of_forall hm) _ hi _
  · apply Eventually.of_forall
    intro R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _)),
      norm_div, norm_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (norm_cutoffVolterraSource_le g hY R x) (norm_nonneg _))
      (Real.rpow_nonneg hx.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (((cutoffVolterraSource_tendsto g hY hx).div_const (x : ℂ)).norm).mul_const _

end

end Erdos287.KuznetsovRadial
