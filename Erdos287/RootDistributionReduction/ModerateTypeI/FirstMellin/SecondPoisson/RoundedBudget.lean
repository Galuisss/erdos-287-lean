import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Counting
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem secondHRoundIndex_budget_M26 {N Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 1 ≤ Y) (hYN : Y ≤ N ^ (10 : ℕ)) :
    ((secondHRoundIndex Y + 1 : ℕ) : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hl := Real.log_le_log (by linarith : 0 < Y) hYN
  rw [Real.log_pow] at hl
  norm_num at hl
  have hc : 1 + 2 * Real.log Y ≤ 100 * Real.log N := by
    linarith [one_le_log_of_M26_quarter_le hN]
  apply (secondHRoundIndex_log_bound hY).trans (hc.trans _)
  simpa only [pow_one] using regular_polylog_budget_M26 hN (J := 1) (by norm_num)

end
end Erdos287.PairPrimeMoment
