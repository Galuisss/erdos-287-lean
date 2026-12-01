import Erdos287.ClassicalDI.IntervalMean.Envelope

/-! Exact weight comparison for the finite interval maximum. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

theorem intervalSup_scale (L : ℝ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hZ : 0 < Z) :
    intervalSup L Z P hZ ≤ (max 1 (Z / Y)) ^ (1 / 2 : ℝ) * intervalSup L Y P hY := by
  apply intervalSup_le L Z hZ hP
  intro I hI hIP
  exact (mean_scale L hY hZ I (fun _ => 1) (nonzero_of_inWindow hP hIP)).trans
    (mul_le_mul_of_nonneg_left (intervalMean_le_sup L Y hY hI hIP _)
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _))

theorem intervalSup_scale_of_le (L : ℝ) {P Y Z : ℝ} (hP : 0 < P) (hY : 0 < Y) (hYZ : Y ≤ Z) :
    intervalSup L Z P (hY.trans_le hYZ) ≤ (Z / Y) ^ (1 / 2 : ℝ) * intervalSup L Y P hY := by
  have h := intervalSup_scale L hP hY (hY.trans_le hYZ)
  have hratio : 1 ≤ Z / Y := (le_div_iff₀ hY).mpr (by simpa using hYZ)
  simpa only [max_eq_right hratio] using h

end
end Erdos287.ClassicalDI.IntervalMean
