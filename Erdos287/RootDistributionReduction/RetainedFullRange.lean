import Erdos287.RootDistributionReduction.RetainedSignedRange

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper LinearSieve

theorem restrictArithmeticFunction_eq_self (Q : Finset ℕ) (w : ArithmeticFunction ℂ)
    (hw : ∀ d, w d ≠ 0 → d ∈ Q) : restrictArithmeticFunction Q w = w := by
  ext d
  rw [restrictArithmeticFunction_apply]
  by_cases hd : d ∈ Q
  · exact ite_eq_left hd
  · have hz : w d = 0 := by by_contra hne; exact hd (hw d hne)
    simp only [hd, ite_false, hz]

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualTwoStageComplexCoefficient_mem_carrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualTwoStageComplexCoefficient A e N hN L R q ≠ 0) : q ∈ actualCarrier A e N hN L R := by
  rw [actualTwoStageComplexCoefficient_apply] at hq
  exact twoStageCoefficient_support (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N) (Complex.ofReal_ne_zero.mp hq)

theorem rangeRhoTwoStageCoefficient_full {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    rangeRhoTwoStageCoefficient A e N hN L R (actualCarrier A e N hN L R) = actualRhoTwoStageCoefficient A e N hN L R := by
  unfold rangeRhoTwoStageCoefficient actualRhoTwoStageCoefficient
  rw [restrictArithmeticFunction_eq_self _ _ (fun q hq ↦ actualTwoStageComplexCoefficient_mem_carrier A e N hN L R hq)]

def retainedFullSignedRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) : ℂ :=
  (∑ d ∈ fusedSieveCarrier N, actualRhoTwoStageCoefficient A e N hN L R d *
    (retainedRootTest A e N hN L R g d : ℂ)) - (actualTwoStageMain A e N hN L R : ℂ) *
      ∑ d ∈ rhoSieveCarrier N, actualRhoCoefficient A N d * (retainedRootTest A e N hN L R g d : ℂ)

theorem retainedFusedSignedRange_full {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) :
    retainedFusedSignedRange A e N hN L R (actualCarrier A e N hN L R) g =
      retainedFullSignedRemainder A e N hN L R g := by
  unfold retainedFusedSignedRange retainedFullSignedRemainder
  rw [rangeRhoTwoStageCoefficient_full, actualCoefficient_main]

/-- The original constructed Rosser/Selberg family remains an exact family
after absorbing the actual ρ square into each well-factorable component. -/
theorem actualRhoTwoStageCoefficient_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] :
    actualRhoTwoStageCoefficient A e N hN L R =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t •
        (actualFamilyWeight A e N hN L R t * actualRhoCoefficient A N) := by
  classical
  have hN1 := one_lt_of_M26_quarter_le hN
  have hPN : ∀ p ∈ largeStagePrimes N, (p : ℝ) ≤ N := by
    intro p hp
    have hpZ := (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1
    have hpz : (p : ℝ) < N ^ (1 / 4 : ℝ) := Nat.lt_ceil.mp hpZ
    exact hpz.le.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one N))
  have he := twoStageArithmeticCoefficient_family_eq_M26 (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) (primeCutoff N)
    (fun p hp ↦ (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1) hN hPN
    (fun _ hp ↦ largeStagePrimes_middle_le hp)
  have hmul := congrArg (fun w : ArithmeticFunction ℂ ↦ w * actualRhoCoefficient A N) he
  simp only [Finset.sum_mul, smul_mul_assoc] at hmul
  unfold actualRhoTwoStageCoefficient actualTwoStageComplexCoefficient
  convert hmul using 1
  apply Finset.sum_congr (by ext t; simp)
  intro t ht
  rfl

end

end Erdos287.PairPrimeMoment
