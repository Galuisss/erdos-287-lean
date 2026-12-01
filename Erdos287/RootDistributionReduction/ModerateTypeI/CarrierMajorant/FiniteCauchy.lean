import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Moduli
import Erdos287.RootDistributionReduction.ModerateTypeI.FamilyCoefficientBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

theorem finite_product_cauchy (S U : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    ‖∑ s ∈ S, ∑ u ∈ U, F s u‖ ^ 2 ≤
      (S.card : ℝ) * U.card * ∑ s ∈ S, ∑ u ∈ U, ‖F s u‖ ^ 2 := by
  calc
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, ‖∑ u ∈ U, F s u‖ ^ 2 := finite_auxiliary_cauchy S _
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, (U.card : ℝ) * ∑ u ∈ U, ‖F s u‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ finite_auxiliary_cauchy U (F s)) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum, ← mul_assoc]

theorem finite_weighted_cauchy {ι : Type*} (S : Finset ι) (a F : ι → ℂ) :
    ‖∑ i ∈ S, a i * F i‖ ^ 2 ≤
      (∑ i ∈ S, ‖a i‖) * ∑ i ∈ S, ‖a i‖ * ‖F i‖ ^ 2 := by
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i ↦ a i * F i)) 2
  simp only [norm_mul] at hnorm
  have hs : ∀ i, Real.sqrt ‖a i‖ * (Real.sqrt ‖a i‖ * ‖F i‖) = ‖a i‖ * ‖F i‖ := by
    intro i
    rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have hg : ∀ i, (Real.sqrt ‖a i‖ * ‖F i‖) ^ 2 = ‖a i‖ * ‖F i‖ ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact hnorm.trans (by
    simpa only [hs, hg, Real.sq_sqrt (norm_nonneg _)] using
      sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt ‖a i‖) (fun i ↦ Real.sqrt ‖a i‖ * ‖F i‖))

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem gammaFamily_block_cauchy_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] (F : RosserFourierIndex N → ℂ) :
    ‖∑ a : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) a * F a‖ ^ 2 ≤
      N ^ (1 / (10 : ℝ) ^ 18) *
        ∑ a : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) a‖ * ‖F a‖ ^ 2 := by
  have hb := largeRosserLevel_bounds_M26 hN
  have h := finite_weighted_cauchy univ
    (rosserFamilyCoefficient (N := N) (largeRosserLevel N)) F
  exact h.trans (mul_le_mul_of_nonneg_right (gammaTypeI_family_l1_budget_M26 hN hb.1 hb.2)
    (sum_nonneg fun a ha ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))

end

end Erdos287.PairPrimeMoment
