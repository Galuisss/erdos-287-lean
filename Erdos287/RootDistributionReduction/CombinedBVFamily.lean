import Erdos287.RootDistributionReduction.CombinedBVRootClasses
import Erdos287.RootDistributionReduction.RetainedFamily
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper

theorem finite_pair_weighted_family {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (w : ι → ArithmeticFunction ℂ) (S : Finset (ℕ × ℕ)) (E : ℕ × ℕ → ℂ) :
    (∑ p ∈ S, (∑ t ∈ T, c t • w t) p.1 * E p) =
      ∑ t ∈ T, c t * ∑ p ∈ S, w t p.1 * E p := by
  classical
  simp only [FactorableUpper.arithmetic_sum_apply, ArithmeticFunction.smul_map, smul_eq_mul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  ring

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def actualCombinedBVSignedRootError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (X : ℝ) : ℂ :=
  ∑ p ∈ combinedBVPairCarrier A e N hN, actualRhoTwoStageCoefficient A e N hN L R p.1 *
    (combinedBVRootClassError A e N hN p.1 p.2 X : ℂ)

theorem actualCombinedBVSignedRootError_eq_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] (X : ℝ) :
    actualCombinedBVSignedRootError A e N hN L R X =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
        combinedBVSignedRootError A e N hN L R t X := by
  classical
  unfold actualCombinedBVSignedRootError
  rw [actualRhoTwoStageCoefficient_family_M26 A e N hN L R]
  exact finite_pair_weighted_family _ _ _ _ _

theorem actual_rosser_family_mass_tiny_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] :
    (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) t‖) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  classical
  have hlevel := largeRosserLevel_bounds_M26 hN
  have hTV : (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) t‖) ≤
      (100 * Real.log N) ^ (4 * 10 ^ 18) := by
    convert rosserFamilyCoefficient_l1_M26 hN hlevel.1 hlevel.2 using 1
    apply sum_congr (by ext t; simp)
    intro t ht
    rfl
  exact hTV.trans (regular_polylog_budget_M26 hN (by norm_num : 4 * 10 ^ 18 ≤ 10 ^ 20))

/-- BV pays the true original Rosser/Selberg×ρ coefficient on its combined
q≤N^.49 carrier after the complete finite Fourier family is reassembled. -/
theorem actualCombinedBVSignedRootError_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] {X : ℝ} (hNX : N ≤ X) :
    ‖actualCombinedBVSignedRootError A e N hN L R X‖ ≤ X ^ (1 - WeightedBV.bvMargin / 16) := by
  have hX := hN.trans hNX
  have hX0 := pos_of_M26_quarter_le hX
  have hN0 := pos_of_M26_quarter_le hN
  have hTV := (actual_rosser_family_mass_tiny_M26 hN).trans
    (Real.rpow_le_rpow hN0.le hNX (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18))
  rw [actualCombinedBVSignedRootError_eq_family_M26 A e N hN L R X]
  calc
    _ ≤ ∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) t‖ *
        X ^ (1 - WeightedBV.bvMargin / 8) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (combinedBVSignedRootError_M26 A e hD hN L R t hNX) (norm_nonneg _)
    _ = (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeRosserLevel N) t‖) *
        X ^ (1 - WeightedBV.bvMargin / 8) := by rw [sum_mul]
    _ ≤ X ^ (1 / (10 : ℝ) ^ 18) * X ^ (1 - WeightedBV.bvMargin / 8) := mul_le_mul_of_nonneg_right hTV (by positivity)
    _ = X ^ (1 / (10 : ℝ) ^ 18 + (1 - WeightedBV.bvMargin / 8)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hX).le (by norm_num [WeightedBV.bvMargin])

end

end Erdos287.PairPrimeMoment
