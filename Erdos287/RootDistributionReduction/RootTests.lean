import Erdos287.RootDistributionReduction.TestDefinitions
import Erdos287.RootDistributionReduction.FiniteAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem baseSieveWeight_tiny_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : (r : ℝ) ≤ 10 * N) :
    baseSieveWeight A e N hN r ≤ N ^ (3 / (10 : ℝ) ^ 18) := by
  have hb := joint_maynardWeight_tiny_M26 A e hD hN hr
  have he : N ^ (2 / (10 : ℝ) ^ 18) ≤ N ^ (3 / (10 : ℝ) ^ 18) :=
    Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)
  unfold baseSieveWeight
  split
  · exact hb.trans he
  · exact Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _

theorem rootTestMass_one {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ℕ → ℝ) :
    rootTestMass A e N hN L R f 1 = singleTestMass A e N hN L R f := by
  rw [rootTestMass, finiteRootMass_eq_divisibility A _ _ _ (by omega : 0 < (1 : ℕ))]
  simp only [one_dvd, ite_true]
  rfl

theorem singleTestMass_prime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    singleTestMass A e N hN L R (A.primeIndicator (e (.inl 0))) =
      smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R := by
  rw [← sum_sourceWeight]
  unfold singleTestMass
  apply Finset.sum_congr rfl
  intro r hr
  simp only [baseSieveWeight, sourceWeight, ite_mul, zero_mul]

theorem rootTestMass_prime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) :
    rootTestMass A e N hN L R (A.primeIndicator (e (.inl 0))) q =
      rootClassMass A e N (one_lt_of_M26_quarter_le hN) L R q := by
  unfold rootTestMass finiteRootMass rootClassMass
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro r hr
  simp only [baseSieveWeight, sourceWeight, ite_mul, zero_mul]

theorem distributionTest_prime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    distributionTest A e N hN L R (A.primeIndicator (e (.inl 0))) = distributionRemainder A e N hN L R := by
  unfold distributionTest distributionRemainder rootClassRemainder
  simp only [singleTestMass_prime, rootTestMass_prime]

theorem stageTestMass_prime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    stageTestMass A e N hN L R (A.primeIndicator (e (.inl 0))) = twoStageMoment A e N hN L R := by
  unfold stageTestMass twoStageMoment
  apply Finset.sum_congr rfl
  intro r hr
  simp only [baseSieveWeight, sourceWeight, ite_mul, zero_mul]

theorem stageTestMass_eq_root_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ℕ → ℝ) :
    stageTestMass A e N hN L R f =
      ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q * rootTestMass A e N hN L R f q := by
  unfold stageTestMass
  have hm (r : ℕ) : 0 < A.primeForm (e (.inl 1)) r := (Nat.zero_le r).trans_lt (primeForm_gt_variable A _ r)
  simp_rw [actualUpperWeight_expansion A e N hN L R (hm _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [rootTestMass, finiteRootMass_eq_divisibility A _ _ _ (actualCarrier_pos A e N hN L R hq), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hdiv : q ∣ A.primeForm (e (.inl 1)) r <;> simp only [hdiv, ite_true, ite_false, mul_zero] <;> ring

theorem distributionTest_eq_stage_sub_model {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (f : ℕ → ℝ) :
    distributionTest A e N hN L R f =
      stageTestMass A e N hN L R f - actualTwoStageMain A e N hN L R * singleTestMass A e N hN L R f := by
  rw [stageTestMass_eq_root_sum, ← actualCoefficient_main A e N hN L R]
  unfold distributionTest
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem stageTestMass_mangoldt {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    stageTestMass A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) =
      mangoldtTwoStageMoment A e N hN L R := by
  unfold stageTestMass mangoldtTwoStageMoment
  apply Finset.sum_congr rfl
  intro r hr
  simp only [baseSieveWeight, rawSieveWeight, ite_mul, zero_mul]
  congr 1
  ring

end

end Erdos287.PairPrimeMoment
