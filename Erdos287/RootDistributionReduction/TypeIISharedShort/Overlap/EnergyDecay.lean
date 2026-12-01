import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.HBEnergyBudget
import Erdos287.RootDistributionReduction.TypeIIDeletionBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIIShared_overlap_exp_budget {v : ℝ} (hv : (2 : ℝ) ^ (4096 : ℕ) ≤ v) :
    Real.exp (4 * v ^ (1 / 1000 : ℝ)) * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 16) := by
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  let w := v ^ (1 / 32 : ℝ)
  have hw : 64 ≤ w := by
    have he : ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      (64 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := by norm_num
      _ = ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) := he.symm
      _ ≤ w := Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hroot : v ^ (1 / 1000 : ℝ) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hsq : w ^ 2 = v ^ (1 / 16 : ℝ) := by
    dsimp only [w]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hv1)]
    norm_num
  have hh := mul_nonneg (sub_nonneg.mpr hw) (Real.rpow_nonneg (zero_le_one.trans hv1) (1 / 32 : ℝ))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hh, hroot, hsq]

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_hb_short_polylog_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (2 + Real.log N) ^ (16 : ℕ) ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hv := one_le_log_of_M26_quarter_le hN
  calc
    _ ≤ (100 * Real.log N) ^ (16 : ℕ) :=
      pow_le_pow_left₀ (by linarith only [hv]) (by linarith only [hv]) _
    _ ≤ (100 * Real.log N) ^ (65552 : ℕ) :=
      pow_le_pow_right₀ (by linarith only [hv]) (by decide)
    _ ≤ _ := typeIIShared_hb_log_energy_budget_M26 hN

end
end Erdos287.PairPrimeMoment
