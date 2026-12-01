import Erdos287.LinearSieve.InitialConstantCalibration
import Erdos287.DispersionExponents
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The numerical two-stage loss at the project's fixed linear-sieve parameter. -/

namespace Erdos287.LinearSieve

open Real

theorem exp_eulerMascheroni_le_three : exp eulerMascheroniConstant ≤ 3 := by
  have hγ : eulerMascheroniConstant ≤ 1 := by linarith [eulerMascheroniConstant_lt_two_thirds]
  exact (Real.exp_le_exp.mpr hγ).trans exp_one_lt_three.le

theorem upper_sieve_parameter_loss :
    upperLinearSieveFunction (4 * (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) ≤
      upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 6 / (10 : ℝ) ^ 7 := by
  rw [upperLinearSieveFunction_initial_calibrated _
      (by norm_num [DispersionExponents.sieveLevel]) (by norm_num [DispersionExponents.sieveLevel]),
    upperLinearSieveFunction_initial_calibrated _
      (by norm_num [DispersionExponents.sieveLevel]) (by norm_num [DispersionExponents.sieveLevel])]
  have hg := exp_eulerMascheroni_le_three
  norm_num [DispersionExponents.sieveLevel]
  nlinarith

theorem upper_sieve_parameter_le_three :
    upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) ≤ 3 := by
  rw [upperLinearSieveFunction_initial_calibrated _
    (by norm_num [DispersionExponents.sieveLevel]) (by norm_num [DispersionExponents.sieveLevel])]
  have hg := exp_eulerMascheroni_le_three
  norm_num [DispersionExponents.sieveLevel]
  nlinarith

theorem twoStage_loss_budget :
    (upperLinearSieveFunction (4 * (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)) +
        106 / (10 : ℝ) ^ 8) / (1 - 1 / (10 : ℝ) ^ 9) ≤
      upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 10 ^ 9)).mpr
  have hl := upper_sieve_parameter_loss
  have hu := upper_sieve_parameter_le_three
  norm_num at hl ⊢
  nlinarith

end Erdos287.LinearSieve
