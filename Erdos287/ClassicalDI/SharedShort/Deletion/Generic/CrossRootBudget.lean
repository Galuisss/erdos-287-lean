import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossRootCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open Erdos287.AffineDivisorMean

attribute [local irreducible] sieveDimension M0

theorem Region.factor_count_exp_bound {ι : Type*} (R : Region ι) :
    (R.factors.card : ℝ) + 1 ≤ Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := by
  have hv := log_ge_one_e24_of_quarter R.common_start
  have hk1 : (1 : ℝ) ≤ sieveDimension := by
    exact_mod_cast (show 1 ≤ sieveDimension from le_trans (by norm_num) Threshold.dimension_ge_26)
  have hcard : (R.factors.card : ℝ) ≤ sieveDimension := by exact_mod_cast R.factor_count
  have hFk : (sieveDimension : ℝ) ≤ R.F * sieveDimension :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) R.F_pos
  have harg : (R.factors.card : ℝ) + 1 ≤ 100 * R.F * sieveDimension := by
    nlinarith only [hcard, hFk, hk1]
  have harg1 : 1 ≤ 100 * R.F * sieveDimension := by
    linarith only [harg, show (0 : ℝ) ≤ R.factors.card from Nat.cast_nonneg _]
  have hlog := Real.log_le_log (show 0 < (R.factors.card : ℝ) + 1 by positivity) harg
  have hbr0 : 0 ≤ Real.log (100 * R.F * sieveDimension) + Real.log (2 + Real.log R.x) :=
    add_nonneg (Real.log_nonneg harg1) (Real.log_nonneg (by linarith only [hv]))
  have hp : (1 : ℝ) ≤ 2 ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  apply Real.le_exp_of_log_le
  exact hlog.trans ((le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hv]))).trans
    ((le_mul_of_one_le_left hbr0 hp).trans (common_scale_bound R.common_start R.fixed_budget)))

theorem rough_two_error_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    20000 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have ha : (1000 : ℝ) ≤ v ^ (1 / 8 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 10 ^ 24) hv
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have he : ((10 : ℝ) ^ 24) ^ (1 / 8 : ℝ) = 1000 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    simpa only [he] using hh
  have hp₁ : v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hp₂ : v ^ (1 / 16 : ℝ) ≤ v ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have he : (v ^ (1 / 8 : ℝ)) ^ 2 = v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast hv0]
    congr 1
    norm_num
  have hlog : Real.log (20000 : ℝ) ≤ 19999 := by
    simpa only [show (20000 : ℝ) - 1 = 19999 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20000)
  calc
    _ = Real.exp (Real.log 20000 + (2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 20000)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [ha, hp₁, hp₂, he, hlog])

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
