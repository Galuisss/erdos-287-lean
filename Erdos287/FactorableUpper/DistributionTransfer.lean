import Erdos287.FactorableUpper.TwoStageFamily

/-! Transfer actual finite signed distribution errors through the constructed family. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def weightedRemainder (Q : Finset ℕ) (E : ℕ → ℂ) (w : ArithmeticFunction ℂ) : ℂ :=
  ∑ d ∈ Q, w d * E d

theorem twoStage_weightedRemainder_eq_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (Q : Finset ℕ) (E : ℕ → ℂ) :
    weightedRemainder Q E (twoStageArithmeticCoefficient S P z N) =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (largeRosserLevel N) t *
        weightedRemainder Q E (twoStageFamilyWeight S P hP z N t) := by
  rw [weightedRemainder, twoStageArithmeticCoefficient_family_eq_M26 S P hP z hz hN hPN hsmall]
  simp only [arithmetic_sum_apply, ArithmeticFunction.smul_map, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine Finset.sum_congr (by ext t; simp) ?_
  intro t ht
  rw [weightedRemainder, mul_sum]
  apply sum_congr rfl
  intro d hd
  ring

theorem twoStage_weightedRemainder_bound_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (Q : Finset ℕ) (E : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (herror : ∀ t : RosserFourierIndex N,
      ‖weightedRemainder Q E (twoStageFamilyWeight S P hP z N t)‖ ≤ B) :
    ‖weightedRemainder Q E (twoStageArithmeticCoefficient S P z N)‖ ≤
      (100 * Real.log N) ^ (4 * 10 ^ 18) * B := by
  rw [twoStage_weightedRemainder_eq_M26 S P hP z hz hN hPN hsmall]
  have hD := largeRosserLevel_bounds_M26 hN
  calc
    _ ≤ ∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t *
        weightedRemainder Q E (twoStageFamilyWeight S P hP z N t)‖ :=
      norm_sum_le (univ : Finset (RosserFourierIndex N)) _
    _ = ∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖ *
        ‖weightedRemainder Q E (twoStageFamilyWeight S P hP z N t)‖ := by
      apply sum_congr rfl
      intro t ht
      exact norm_mul _ _
    _ ≤ ∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖ * B :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (herror t) (norm_nonneg _))
    _ = (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) * B :=
      (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (rosserFamilyCoefficient_l1_M26 hN hD.1 hD.2) hB

end

end Erdos287.FactorableUpper
