import Erdos287.SpectralProbe.LogTestProfile

/-! The actual source logarithmic test extends to a smooth compact physical function on all ℝ. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe
open scoped Topology ContDiff

theorem logTest_physical_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ g.physical := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have he : g.physical =ᶠ[𝓝 x] fun t => g.profile (Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ite_eq_left ht
    exact (g.smooth.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')).congr_of_eventuallyEq he
  · have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
    have hxl : x < Real.exp (-10) / Y := lt_of_le_of_lt (not_lt.mp hx) hl
    have he : g.physical =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hxl] with t ht
      by_contra hn
      exact not_le_of_gt ht (logTest_physical_support g hY hn).1
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem logTest_physical_hasCompactSupport {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    HasCompactSupport g.physical :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩)

end

end Erdos287.KuznetsovRadial
