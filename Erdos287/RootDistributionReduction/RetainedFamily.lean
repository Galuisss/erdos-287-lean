import Erdos287.RootDistributionReduction.RetainedFullRange

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper LinearSieve

theorem weightedRemainder_finite_family {ι : Type*} (T : Finset ι) (c : ι → ℂ)
    (w : ι → ArithmeticFunction ℂ) (Q : Finset ℕ) (E : ℕ → ℂ) :
    weightedRemainder Q E (∑ t ∈ T, c t • w t) =
      ∑ t ∈ T, c t * weightedRemainder Q E (w t) := by
  unfold weightedRemainder
  simp only [FactorableUpper.arithmetic_sum_apply, ArithmeticFunction.smul_map, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualTwoStageComplexCoefficient_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) [NeZero (codeModulus N)] :
    actualTwoStageComplexCoefficient A e N hN L R =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t • actualFamilyWeight A e N hN L R t := by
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
  unfold actualTwoStageComplexCoefficient
  convert he using 1
  apply Finset.sum_congr (by ext t; simp)
  intro t ht
  rfl

theorem actualTwoStageMain_eq_weightedRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (actualTwoStageMain A e N hN L R : ℂ) =
      weightedRemainder (actualCarrier A e N hN L R) (fun q ↦ (LinearSieve.primeDensity q : ℂ))
        (actualTwoStageComplexCoefficient A e N hN L R) := by
  rw [← actualCoefficient_main A e N hN L R, complex_finset_sum]
  unfold weightedRemainder
  apply Finset.sum_congr rfl
  intro q hq
  rw [Complex.ofReal_mul, actualTwoStageComplexCoefficient_apply]

def retainedFamilyFunctional {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) (w : ArithmeticFunction ℂ) : ℂ :=
  weightedRemainder (fusedSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ))
      (w * actualRhoCoefficient A N) -
    weightedRemainder (actualCarrier A e N hN L R) (fun q ↦ (LinearSieve.primeDensity q : ℂ)) w *
      weightedRemainder (rhoSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ)) (actualRhoCoefficient A N)

/-- The complete actual signed error is the original finite Fourier family
of explicit retained-tuple functionals, with the ρ-convolved WF weight in each. -/
theorem retainedFullSignedRemainder_eq_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) [NeZero (codeModulus N)] :
    retainedFullSignedRemainder A e N hN L R g =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
        retainedFamilyFunctional A e N hN L R g (actualFamilyWeight A e N hN L R t) := by
  classical
  change weightedRemainder (fusedSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ))
      (actualRhoTwoStageCoefficient A e N hN L R) - (actualTwoStageMain A e N hN L R : ℂ) *
      weightedRemainder (rhoSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ)) (actualRhoCoefficient A N) = _
  rw [actualRhoTwoStageCoefficient_family_M26 A e N hN L R, weightedRemainder_finite_family,
    actualTwoStageMain_eq_weightedRemainder, actualTwoStageComplexCoefficient_family_M26 A e N hN L R,
    weightedRemainder_finite_family, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr (by ext t; simp)
  intro t ht
  unfold retainedFamilyFunctional
  ring

end

end Erdos287.PairPrimeMoment
