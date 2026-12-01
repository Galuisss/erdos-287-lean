import Erdos287.ClassicalDI.CorrectedBound.AveragedMass

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory

set_option backward.isDefEq.respectTransparency false

theorem intervalSup_scale (L : ℝ) {Y Z P : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hP : 0 < P) :
    IntervalMean.intervalSup L Y P hY ≤
      (max 1 (Y / Z)) ^ (1 / 2 : ℝ) * IntervalMean.intervalSup L Z P hZ := by
  apply IntervalMean.intervalSup_le L Y hY hP
  intro I hI hIP
  apply (IntervalMean.mean_scale L hZ hY I (fun _ => 1)
    (IntervalMean.nonzero_of_inWindow hP hIP)).trans
  exact mul_le_mul_of_nonneg_left
    (IntervalMean.intervalMean_le_sup L Z hZ hI hIP _)
    (Real.rpow_nonneg (by positivity) _)

theorem intervalSup_mono_height (L : ℝ) {Y Z P : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hP : 0 < P) (hYZ : Y ≤ Z) :
    IntervalMean.intervalSup L Y P hY ≤ IntervalMean.intervalSup L Z P hZ := by
  have hh := intervalSup_scale L hY hZ hP
  simpa only [max_eq_left ((div_le_one hZ).mpr hYZ), Real.one_rpow, one_mul] using hh

theorem firstMassBudget_mono_height {U V P Y Z F : ℝ}
    (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z) (hYZ : Y ≤ Z) (hF : 0 ≤ F) :
    firstMassBudget U V P Y F hY ≤ firstMassBudget U V P Z F hZ := by
  unfold firstMassBudget
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (intervalSup_mono_height (U * V) hY hZ hP hYZ)
      (intervalSup_mono_height (2 * (U * V)) hY hZ hP hYZ))
        (intervalSup_mono_height (4 * (U * V)) hY hZ hP hYZ)) hF)

end

end Erdos287.ClassicalDI.CorrectedBound
