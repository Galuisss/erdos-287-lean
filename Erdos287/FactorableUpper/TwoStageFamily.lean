import Erdos287.FactorableUpper.FiniteFamily

/-! A finite well-factorable expansion of the actual two-stage arithmetic coefficient. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset Chen.LinearSieve
open scoped Classical

attribute [local irreducible] sieveDimension M26

def twoStageArithmeticCoefficient (S : BoundingSieve) (P : Finset ℕ) (z : ℕ) (N : ℝ) :
    ArithmeticFunction ℂ :=
  rosserArithmeticCoefficient P z true (largeRosserLevel N) * smallPrimeCoefficient S N

def twoStageFamilyWeight (S : BoundingSieve) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ) (N : ℝ) [NeZero (codeModulus N)] (t : RosserFourierIndex N) :
    ArithmeticFunction ℂ :=
  rosserFamilyWeight P hP z (largeRosserLevel N) N t * smallPrimeCoefficient S N

theorem twoStageFamilyWeight_wellFactorable_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 3) (N ^ DispersionExponents.sieveLevel)
      (twoStageFamilyWeight S P hP z N t) :=
  smallPrimeConvolution_wellFactorable_M26 S hN _ _
    (rosserFamilyWeight_wellFactorable_M26 P hP z hN hsmall t)

theorem rosserArithmeticCoefficient_family_eq_M26 (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    rosserArithmeticCoefficient P z true (largeRosserLevel N) =
      ∑ t : RosserFourierIndex N,
        rosserFamilyCoefficient (largeRosserLevel N) t •
          rosserFamilyWeight P hP z (largeRosserLevel N) N t := by
  have hD := largeRosserLevel_bounds_M26 hN
  have hN1 : 1 < N := (by norm_num : (1 : ℝ) < 10 ^ 30).trans_le (encoding_scale_large_M26 hN)
  have hlen : ∀ ps ∈ rosserTerms P z true (largeRosserLevel N), ps.length ≤ 10 ^ 18 := by
    intro ps hps
    exact rosserTerms_length_le P hP z true hD.1 hD.2 hN1 (10 ^ 18) (by norm_num)
      (by intro p hp; convert hsmall p hp using 1 <;> norm_num) hps
  ext n
  rw [arithmetic_sum_apply]
  simp only [ArithmeticFunction.smul_map, smul_eq_mul]
  exact rosserArithmeticCoefficient_fourier_M26 P hP z hz hN hPN hD.1 hD.2 hlen n

set_option linter.constructorNameAsVariable false in
theorem twoStageArithmeticCoefficient_family_eq_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    twoStageArithmeticCoefficient S P z N = ∑ t : RosserFourierIndex N,
      rosserFamilyCoefficient (largeRosserLevel N) t • twoStageFamilyWeight S P hP z N t := by
  rw [twoStageArithmeticCoefficient, rosserArithmeticCoefficient_family_eq_M26 P hP z hz hN hPN hsmall,
    sum_mul]
  apply sum_congr rfl
  intro t ht
  simpa only [one_smul, mul_one, twoStageFamilyWeight] using arithmetic_smul_mul
    (rosserFamilyCoefficient (largeRosserLevel N) t) 1
    (rosserFamilyWeight P hP z (largeRosserLevel N) N t) (smallPrimeCoefficient S N)

theorem twoStageCoefficient_factorable_M26 (S : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (z : ℕ) (hz : ∀ p ∈ P, p < z) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N)
    (hsmall : ∀ p ∈ P, N ^ (1 / (10 : ℝ) ^ 18) ≤ p) :
    twoStageArithmeticCoefficient S P z N = (∑ t : RosserFourierIndex N,
      rosserFamilyCoefficient (largeRosserLevel N) t • twoStageFamilyWeight S P hP z N t) ∧
      (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) ≤
        (100 * Real.log N) ^ (4 * 10 ^ 18) ∧
      ∀ t : RosserFourierIndex N, DivisorWellFactorable (10 ^ 18 + 3)
        (N ^ DispersionExponents.sieveLevel) (twoStageFamilyWeight S P hP z N t) := by
  have hD := largeRosserLevel_bounds_M26 hN
  exact ⟨twoStageArithmeticCoefficient_family_eq_M26 S P hP z hz hN hPN hsmall,
    rosserFamilyCoefficient_l1_M26 hN hD.1 hD.2,
    twoStageFamilyWeight_wellFactorable_M26 S P hP z hN hsmall⟩

end

end Erdos287.FactorableUpper
