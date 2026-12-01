import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.Geometry
import Erdos287.RootDistributionReduction.TypeIISharedShort.SecondTail.Budget

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_second_physical_scale_M26 {N D C U v P T : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : 1 ≤ D)
    (hC : N ^ (1 / 10000 : ℝ) ≤ C) (hv : 1 ≤ v)
    (hU : 0 < U) (hP : 0 < P) (hT : 0 < T)
    (hPcap : P ≤ 2 * DITail.height N v C D) (hTL : T ≤ U * v) :
    100 * Real.exp 6 ≤ v * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T)) := by
  have hC1 : 1 ≤ C :=
    (Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans hC
  exact typeIIShared_second_physical_scale_lower (pos_of_M26_quarter_le hN) hD hC1 hv hU hP hT
    hPcap hTL (by positivity) ((typeIIShared_second_Y_budget_M26 hN).trans hC)

end
end Erdos287.PairPrimeMoment
