import Erdos287.ClassicalDI.IntervalMean.InitialEstimate
import Erdos287.ClassicalDI.IntervalMean.RecursionSolve

/-! The classical interval-coefficient level average at its natural height, with closed constants. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

theorem interval_average_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    intervalSup L (L ^ 2 / P) P
      (div_pos (pow_pos (zero_lt_one.trans_le hL) _) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 5 * d) * P := by
  exact interval_average_bound_of_initial
    (fun hL hP hY => interval_initial_bound hL hP hY) hL hP hPL

theorem interval_mean_average_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L)
    (I : Finset ℤ) (hI : IsInterval I) (hIP : InWindow I P) (hn0 : ∀ n ∈ I, n ≠ 0) :
    mean L (L ^ 2 / P) I (fun _ => 1) hn0 ≤ averageConstant * L ^ (1 + 5 * d) * P := by
  have hY := div_pos (pow_pos (zero_lt_one.trans_le hL) 2) (zero_lt_one.trans_le hP)
  exact (intervalMean_le_sup L (L ^ 2 / P) hY hI hIP hn0).trans (interval_average_bound hL hP hPL)

end
end Erdos287.ClassicalDI.IntervalMean
