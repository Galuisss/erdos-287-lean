import Erdos287.PairPrimeMoment.Remainder
import Erdos287.FactorableUpper.DistributionTransfer

open scoped Classical

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients LinearSieve FactorableUpper

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

def distributionFunctional {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (a : ArithmeticFunction ℂ) : ℂ :=
  ∑ q ∈ actualCarrier A e N hN L R, a q *
    (rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q : ℂ)

def actualFamilyWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    [NeZero (codeModulus N)] (t : RosserFourierIndex N) : ArithmeticFunction ℂ :=
  twoStageFamilyWeight (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) (primeCutoff N) N t

/-- The actual finite root discrepancy is the original well-factorable family applied
to its concrete finite root-class error. -/
theorem actual_distribution_factorable_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    [NeZero (codeModulus N)] :
    (distributionRemainder A e N hN L R : ℂ) =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
        distributionFunctional A e N hN L R (actualFamilyWeight A e N hN L R t) := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hPN : ∀ p ∈ largeStagePrimes N, (p : ℝ) ≤ N := by
    intro p hp
    have hpZ := (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1
    have hpz : (p : ℝ) < N ^ (1 / 4 : ℝ) := Nat.lt_ceil.mp hpZ
    exact hpz.le.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))
  let E := fun q ↦ (rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q : ℂ)
  have he := twoStage_weightedRemainder_eq_M26 (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) (primeCutoff N)
    (fun p hp ↦ (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1) hN hPN
    (fun _ hp ↦ largeStagePrimes_middle_le hp) (actualCarrier A e N hN L R) E
  have hleft : (distributionRemainder A e N hN L R : ℂ) =
      weightedRemainder (actualCarrier A e N hN L R) E
        (twoStageArithmeticCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N) (primeCutoff N) N) := by
    unfold distributionRemainder weightedRemainder
    push_cast
    apply Finset.sum_congr rfl
    intro q hq
    rw [← twoStageCoefficient_ofReal_eq_original (smallStageSieve A e N hN L R) (largeStagePrimes N)
      (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) q]
    rfl
  rw [hleft]
  convert he using 1
  apply Finset.sum_congr (by ext t; simp)
  intro t ht
  rfl

theorem actualFamilyWeight_wellFactorable_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    [NeZero (codeModulus N)] (t : RosserFourierIndex N) :
    DivisorWellFactorable (10 ^ 18 + 3) (N ^ DispersionExponents.sieveLevel) (actualFamilyWeight A e N hN L R t) := by
  unfold actualFamilyWeight
  exact twoStageFamilyWeight_wellFactorable_M26 _ _ _ _ hN (fun _ hp ↦ largeStagePrimes_middle_le hp) t

end

end Erdos287.PairPrimeMoment
