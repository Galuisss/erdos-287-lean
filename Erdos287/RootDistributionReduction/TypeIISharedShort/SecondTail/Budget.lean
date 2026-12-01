import Erdos287.RootDistributionReduction.RegularBudgets
import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_second_Y_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    80 * Real.pi ^ 2 * (100 * Real.exp 6) ^ 2 * N ^ DITail.omega ≤
      N ^ (1 / 10000 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hpi : Real.pi ^ 2 ≤ 16 := by
    nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have he : (Real.exp (6 : ℝ)) ^ 2 = Real.exp 12 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hc : 80 * Real.pi ^ 2 * (100 * Real.exp 6) ^ 2 ≤ N ^ DITail.omega := by
    calc
      _ = 800000 * Real.pi ^ 2 * Real.exp 12 := by rw [mul_pow, he]; ring
      _ ≤ 800000 * 16 * Real.exp 12 := by gcongr
      _ = 12800000 * Real.exp 12 := by ring
      _ ≤ Real.exp 12800000 * Real.exp 12 := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith only [Real.add_one_le_exp (12800000 : ℝ)]
      _ = Real.exp 12800012 := by rw [← Real.exp_add]; norm_num
      _ ≤ N ^ DITail.omega := by
        rw [Real.rpow_def_of_pos hN0]
        apply Real.exp_le_exp.mpr
        have hlog := log_scale_lower_M26 hN
        unfold DITail.omega
        nlinarith only [hlog]
  calc
    _ ≤ N ^ DITail.omega * N ^ DITail.omega :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN0.le _)
    _ = N ^ (2 * DITail.omega) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])

end
end Erdos287.PairPrimeMoment
