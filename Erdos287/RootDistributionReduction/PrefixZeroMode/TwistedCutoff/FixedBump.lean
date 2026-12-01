import Erdos287.RootDistributionReduction.PrefixZeroMode.TwistedCutoff.FixedScale
import Erdos287.RootDistributionReduction.FixedPoissonLogTest

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

theorem poissonBumpLogTest_derivativeBudget_fixed {Y : ℝ} (hY : 100 * Real.exp 3 ≤ Y) :
    BesselTransform.derivativeBudget (poissonBumpLogTest DICutoff.order Y hY) ≤ fixedSourceConstant ^ 2 := by
  have hi (j : ℕ) (hj : j ∈ range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (poissonBumpLogTest DICutoff.order Y hY).profile u‖) ≤ 5 * fixedSourceConstant := by
    have hj6 : j ≤ 6 := by have hh := mem_range.mp hj; omega
    change (∫ u : ℝ, ‖iteratedDeriv j (fun u ↦ DICutoff.schwartzPhi DICutoff.order (u + (Real.log Y + 2))) u‖) ≤ _
    rw [iteratedDeriv_comp_add_const]
    change (∫ u : ℝ, (fun t ↦ ‖iteratedDeriv j (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t‖)
      (u + (Real.log Y + 2))) ≤ _
    rw [integral_add_right_eq_self (fun t : ℝ ↦
      ‖iteratedDeriv j (DICutoff.schwartzPhi DICutoff.order : ℝ → ℂ) t‖) (Real.log Y + 2)]
    apply (DICutoff.schwartzPhi_derivative_l1_bound DICutoff.order j
      (hj6.trans (by norm_num [DICutoff.order]))).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 5)
    exact (pow_le_pow_right₀ (by norm_num [DICutoff.order] : (1 : ℝ) ≤ 16 * (DICutoff.order + 1 : ℝ)) hj6).trans
      (by norm_num [DICutoff.order, fixedSourceConstant])
  unfold BesselTransform.derivativeBudget
  apply (sum_le_sum hi).trans
  simp only [sum_const, card_range, nsmul_eq_mul]
  norm_num [fixedSourceConstant]

theorem poissonBumpLogTest_mellin_budget_fixed {Y : ℝ} (hY : 100 * Real.exp 3 ≤ Y) (s : ℝ) :
    BesselTransform.derivativeBudget
      ((poissonBumpLogTest DICutoff.order Y hY).mellinTwist (-2 * Real.pi * s)) ≤
        fixedSourceConstant ^ 4 * (1 + |s|) ^ (6 : ℕ) := by
  have hb := poissonBumpLogTest_derivativeBudget_fixed hY
  have hg := BesselTransform.derivativeBudget_nonneg (poissonBumpLogTest DICutoff.order Y hY)
  have hp : (1 + |-2 * Real.pi * s|) ^ (6 : ℕ) ≤ 8 ^ (6 : ℕ) * (1 + |s|) ^ (6 : ℕ) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg Real.pi_nonneg]
    norm_num
    nlinarith only [Real.pi_lt_four, abs_nonneg s,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg s)]
  have hc : (448 : ℝ) * 8 ^ (6 : ℕ) ≤ fixedSourceConstant ^ 2 := by norm_num [fixedSourceConstant]
  have hC0 : 0 < fixedSourceConstant := zero_lt_one.trans_le fixedSourceConstant_one_le
  apply (BesselTransform.derivativeBudget_mellinTwist _ _).trans
  calc
    _ ≤ 448 * (8 ^ (6 : ℕ) * (1 + |s|) ^ (6 : ℕ)) * fixedSourceConstant ^ 2 := by gcongr
    _ = (448 * 8 ^ (6 : ℕ)) * fixedSourceConstant ^ 2 * (1 + |s|) ^ (6 : ℕ) := by ring
    _ ≤ (fixedSourceConstant ^ 2 * fixedSourceConstant ^ 2) * (1 + |s|) ^ (6 : ℕ) := by gcongr
    _ = _ := by ring

end

end Erdos287.PairPrimeMoment
