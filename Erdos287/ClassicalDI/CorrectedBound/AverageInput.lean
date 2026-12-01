import Erdos287.ClassicalDI.CorrectedBound.MassAlgebra
import Erdos287.ClassicalDI.IntervalMean.Final

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open IntervalMean

set_option backward.isDefEq.respectTransparency false

theorem averaged_firstMassBudget {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      averagedMassConstant * F * (U * V) ^ (1 + 5 * d) * P := by
  have hP0 := zero_lt_one.trans_le hP
  have hZ₂ : 0 < (2 * (U * V)) ^ 2 / P := by positivity
  have hZ₄ : 0 < (4 * (U * V)) ^ 2 / P := by positivity
  have hs₂ : (U * V) ^ 2 / P ≤ (2 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  have hs₄ : (U * V) ^ 2 / P ≤ (4 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  apply firstMassBudget_of_three_intervals hU hV hL hP0 hPL hF hZ
  · exact interval_average_bound hL hP hPL
  · exact (intervalSup_mono_height (2 * (U * V)) hZ hZ₂ hP0 hs₂).trans
      (interval_average_bound (by linarith) hP (by linarith))
  · exact (intervalSup_mono_height (4 * (U * V)) hZ hZ₄ hP0 hs₄).trans
      (interval_average_bound (by linarith) hP (by linarith))

theorem averaged_firstMassBudget_factored {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      (averagedMassConstant * F * (U * V) ^ (5 * d)) * (U * V) * P := by
  apply (averaged_firstMassBudget hU hV hL hP hPL hF hZ).trans_eq
  rw [Real.rpow_add (mul_pos hU hV), Real.rpow_one]
  ring

end

end Erdos287.ClassicalDI.CorrectedBound
