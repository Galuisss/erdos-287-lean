import Erdos287.RootDistributionReduction.ModerateTypeI.Factorization

namespace Erdos287.PairPrimeMoment

noncomputable section

open FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem gammaTypeI_family_l1_budget_M26 {D N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)] (hD : 1 < D) (hDN : D ≤ N) :
    (∑ a : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) D a‖) ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  have hpoly : (100 * Real.log N) ^ (4 * 10 ^ 18 : ℕ) ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    regular_polylog_budget_M26 hN (by norm_num : (4 * 10 ^ 18 : ℕ) ≤ 10 ^ 20)
  have hl1 := rosserFamilyCoefficient_l1_M26 (N := N) (D := D) hN hD hDN
  have h := hl1.trans hpoly
  with_reducible
    convert h using 1
    apply Finset.sum_congr
    · ext a
      simp only [Finset.mem_univ]
    · intro a ha
      rfl

end

end Erdos287.PairPrimeMoment
