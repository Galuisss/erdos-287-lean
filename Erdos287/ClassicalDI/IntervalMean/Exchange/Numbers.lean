import Erdos287.ClassicalDI.IntervalMean.Constants
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section

lemma numerical_geometry_coefficient : (10 : ℝ)^60*Real.exp 301200 ≤ Real.exp 600000 := by
  have hp : (2 : ℝ)^200≤Real.exp 200 := by
    calc
      _ ≤ (Real.exp 1)^200 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 200
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hn : (10 : ℝ)^60≤(2 : ℝ)^200 := by norm_num
  calc
    _ ≤ Real.exp 200*Real.exp 301200 := mul_le_mul_of_nonneg_right (hn.trans hp) (Real.exp_pos _).le
    _ = Real.exp 301400 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

lemma numerical_ordinary_coefficient : (10 : ℝ)^52*Real.exp 301200 ≤ Real.exp 600000 := by
  exact (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ)^52≤10^60) (Real.exp_pos _).le).trans
    numerical_geometry_coefficient

lemma numerical_source_coefficient : (10 : ℝ)^15*Real.exp 301200 ≤ Real.exp 600000 := by
  exact (mul_le_mul_of_nonneg_right (by norm_num : (10 : ℝ)^15≤10^60) (Real.exp_pos _).le).trans
    numerical_geometry_coefficient

lemma numerical_exceptional_coefficient : (36*Real.exp 200*(10 : ℝ)^16)*(10 : ℝ)^35 ≤ Real.exp 600000 := by
  calc
    _ = (36*(10 : ℝ)^51)*Real.exp 200 := by ring
    _ ≤ (10 : ℝ)^60*Real.exp 301200 := by
      gcongr
      · norm_num
      · norm_num
    _ ≤ _ := numerical_geometry_coefficient

lemma numerical_once_exchange_coefficient : 64*Real.exp 600000 ≤ exchangeConstant := by
  have h : (64 : ℝ)≤Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
  calc
    _ ≤ Real.exp 100*Real.exp 600000 := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Real.exp 600100 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num [exchangeConstant])

end
end Erdos287.ClassicalDI.IntervalMean
