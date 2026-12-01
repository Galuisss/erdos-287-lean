import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Closed constants for the classical interval-coefficient level average. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

def d : ℝ := 1 / 10 ^ 15
def epsilon : ℝ := d / 10
def v : ℝ := 1 / 10 ^ 18
def initialConstant : ℝ :=
  Real.exp (10 ^ 9) * (10 ^ 8 / v) ^ (20 : ℕ) *
    (2 / v) ^ ((2 : ℝ) ^ (1 / v + 1))
def exchangeConstant : ℝ := Real.exp (10 ^ 9)
def recursionExponent : ℕ := 10 ^ 50
def recursionThreshold : ℝ := (2 : ℝ) ^ recursionExponent
def averageExponent : ℕ := 10 ^ 22
def averageConstant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ averageExponent)
def initialExponent : ℕ := 10 ^ 20
def initialConstantMajorant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ initialExponent)
def exchangeDyadicFactor : ℝ := (2 : ℝ) ^ (17 : ℕ)

theorem d_pos : 0 < d := by norm_num [d]
theorem d_le_one_tenth : d ≤ 1 / 10 := by norm_num [d]
theorem epsilon_pos : 0 < epsilon := div_pos d_pos (by norm_num)
theorem v_pos : 0 < v := by norm_num [v]
theorem initialConstant_pos : 0 < initialConstant := by
  have hv := v_pos
  unfold initialConstant
  positivity
theorem exchangeConstant_pos : 0 < exchangeConstant := Real.exp_pos _
theorem recursionThreshold_pos : 0 < recursionThreshold := pow_pos (by norm_num) _
theorem averageConstant_pos : 0 < averageConstant := Real.rpow_pos_of_pos (by norm_num) _

end
end Erdos287.ClassicalDI.IntervalMean
