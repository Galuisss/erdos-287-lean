import Erdos287.ClassicalDI.SieveModel.RhoFamily

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve Erdos287.FactorableUpper Erdos287.PairPrimeMoment
open scoped Classical

set_option maxRecDepth 2048
set_option linter.constructorNameAsVariable false

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  smallStageSieve ClassicalDI.FactorableUpper.twoStageFamilyWeight
  ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient
  Erdos287.FactorableUpper.rosserFamilyCoefficient

theorem largeStagePrimes_le_scale {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {p : ℕ} (hp : p ∈ largeStagePrimes N) : (p : ℝ) ≤ N := by
  have hpz : (p : ℝ) < N ^ (1 / 4 : ℝ) :=
    Nat.lt_ceil.mp (mem_siftingPrimes.mp (mem_filter.mp hp).1).2.1
  exact hpz.le.trans ((Real.rpow_le_rpow_of_exponent_le
    (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))

theorem complexCoefficient_family_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)] :
    complexCoefficient A e N hN L R =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeSieveLevel N) t •
        actualFamilyWeight A e N hN L R t := by
  classical
  have he := ClassicalDI.FactorableUpper.twoStageArithmeticCoefficient_family_eq
    (smallStageSieve A e N hN L R) (largeStagePrimes N) (fun _ hp => largeStagePrimes_prime hp)
    (primeCutoff N) (fun p hp => (mem_siftingPrimes.mp (mem_filter.mp hp).1).2.1)
    (Threshold.legacy_quarter_le hN) (fun p hp => largeStagePrimes_le_scale hN hp)
    (fun _ hp => largeStagePrimes_middle_le hp)
  unfold complexCoefficient actualFamilyWeight largeSieveLevel
  with_reducible
    convert he using 1
    apply Finset.sum_congr (by ext t; simp)
    intro t ht
    rfl

theorem actualRhoTwoStageCoefficient_family_eq {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) [NeZero (codeModulus N)] :
    actualRhoTwoStageCoefficient A e N hN L R =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeSieveLevel N) t •
        actualRhoFamilyWeight A e N hN L R t := by
  unfold actualRhoTwoStageCoefficient actualRhoFamilyWeight
  rw [complexCoefficient_family_eq, sum_mul]
  apply sum_congr rfl
  intro t ht
  exact smul_mul_assoc _ _ _

theorem familyCoefficient_l1_bound {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    [NeZero (codeModulus N)] :
    (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (N := N) (largeSieveLevel N) t‖) ≤
      (100 * Real.log N) ^ (4 * 10 ^ 18) := by
  have hl := ClassicalDI.FactorableUpper.largeRosserLevel_bounds (Threshold.legacy_quarter_le hN)
  have he := rosserFamilyCoefficient_l1_M26 (N := N)
    (D := ClassicalDI.FactorableUpper.largeRosserLevel N) (Threshold.legacy_quarter_le hN) hl.1 hl.2
  unfold largeSieveLevel
  with_reducible
    convert he using 1
    apply Finset.sum_congr (by ext t; simp)
    intro t ht
    rfl

end
end Erdos287.ClassicalDI.SieveModel
