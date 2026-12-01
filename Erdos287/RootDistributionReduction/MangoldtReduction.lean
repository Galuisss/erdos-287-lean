import Erdos287.RootDistributionReduction.HeathBrownBlocks

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients LinearSieve

attribute [local irreducible] sieveDimension M26

def mangoldtDistributionRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  distributionTest A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r))

theorem actualTwoStageMain_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    0 ≤ actualTwoStageMain A e N hN L R := by
  let S := smallStageSieve A e N hN L R
  have hR : 1 ≤ Selberg.smallPrimeLevel N := by have := (Selberg.smallPrime_scales_M26 hN).1; omega
  have hsmall : 0 ≤ ∑ d ∈ S.prodPrimes.divisors, Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d * S.nu d := by
    rw [Selberg.expandedCoefficient_main S hR]
    exact div_nonneg (by norm_num) (Selberg.truncatedSelbergDenominator_pos S hR).le
  have hbounds := Chen.LinearSieve.rosserEval_bounds (largeStagePrimes N) LinearSieve.primeDensity
    (fun p hp ↦ ⟨(LinearSieve.primeDensity_bounds (largeStagePrimes_prime hp) (largeStagePrimes_odd_M26 hN hp)).1,
      (LinearSieve.primeDensity_bounds (largeStagePrimes_prime hp) (largeStagePrimes_odd_M26 hN hp)).2.le⟩)
    (primeCutoff N) (largeSieveLevel N)
  have hV := LinearSieve.primeDensity_sieveProduct_pos (largeStagePrimes N) (fun _ hp ↦ largeStagePrimes_prime hp)
    (fun _ hp ↦ largeStagePrimes_odd_M26 hN hp) (primeCutoff N)
  unfold actualTwoStageMain
  rw [LinearSieve.twoStageMain_eq_product]
  exact mul_nonneg hsmall (hV.le.trans hbounds.2)

theorem actualTwoStageMain_abs_le_four {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    |actualTwoStageMain A e N hN L R| ≤ 4 := by
  have hy := (rhoPrimeCutoff_bounds_M26 hN).1
  have hV : Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      have hpN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))
    · intro p hp
      have hpN := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  have hF0 : 0 ≤ upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6 := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [DispersionExponents.sieveLevel])
      (by norm_num [DispersionExponents.sieveLevel])]
    norm_num [DispersionExponents.sieveLevel]
    positivity
  rw [abs_of_nonneg (actualTwoStageMain_nonneg A e N hN L R)]
  apply (actualTwoStageMain_bound_M26 A e N hN L R).trans
  apply (mul_le_mul_of_nonneg_right hV hF0).trans
  have hF := upper_sieve_parameter_le_three
  norm_num
  linarith only [hF]

/-- All prime powers in the actual finite root-distribution functional are paid at once. -/
theorem mangoldtDistributionRemainder_prime_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) :
    |mangoldtDistributionRemainder A e N hN L R - distributionRemainder A e N hN L R| ≤ N ^ (99 / 100 : ℝ) := by
  let f := fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)
  let p := A.primeIndicator (e (.inl 0))
  have hN0 := pos_of_M26_quarter_le hN
  have hbase := weighted_normalizedMangoldt_prime_error_M26 A hD hN (e (.inl 0)) L R hNL hRN
    (baseSieveWeight A e N hN) (fun r _ ↦ baseSieveWeight_nonneg A e N hN r)
    (fun r hr ↦ baseSieveWeight_tiny_M26 A e hD hN
      ((by exact_mod_cast (Finset.mem_Ioc.mp hr).2 : (r : ℝ) ≤ R).trans hRN))
  have hbaseAbs : |singleTestMass A e N hN L R f - singleTestMass A e N hN L R p| ≤ N ^ (9 / 10 : ℝ) := by
    dsimp only [singleTestMass, f, p]
    rw [abs_of_nonneg hbase.1]
    exact hbase.2
  have hstage : |stageTestMass A e N hN L R f - stageTestMass A e N hN L R p| ≤ N ^ (9 / 10 : ℝ) := by
    rw [stageTestMass_mangoldt, stageTestMass_prime]
    exact mangoldtTwoStageMoment_prime_error_M26 A e hD hN L R hNL hRN
  have hC := actualTwoStageMain_abs_le_four A e N hN L R
  have heq : mangoldtDistributionRemainder A e N hN L R - distributionRemainder A e N hN L R =
      (stageTestMass A e N hN L R f - stageTestMass A e N hN L R p) -
        actualTwoStageMain A e N hN L R * (singleTestMass A e N hN L R f - singleTestMass A e N hN L R p) := by
    rw [← distributionTest_prime A e N hN L R, mangoldtDistributionRemainder,
      distributionTest_eq_stage_sub_model, distributionTest_eq_stage_sub_model]
    dsimp [f, p]
    ring
  rw [heq]
  calc
    _ ≤ |stageTestMass A e N hN L R f - stageTestMass A e N hN L R p| +
        |actualTwoStageMain A e N hN L R * (singleTestMass A e N hN L R f - singleTestMass A e N hN L R p)| := abs_sub _ _
    _ ≤ N ^ (9 / 10 : ℝ) + 4 * N ^ (9 / 10 : ℝ) := by
      rw [abs_mul]
      exact add_le_add hstage (mul_le_mul hC hbaseAbs (abs_nonneg _) (by norm_num))
    _ = 5 * N ^ (9 / 10 : ℝ) := by ring
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (9 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (5 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M26 A hD hN).2.2) (by positivity)
    _ = N ^ ((1 / 1000 : ℝ) + 9 / 10) := (Real.rpow_add (pos_of_M26_quarter_le hN) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)

def rootHBExpansion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R q : ℕ) : ℂ :=
  ∑ a ∈ rootClasses A (e (.inl 1)) q,
    ∑ b ∈ dyadicSlices (Finset.Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)),
      (4 * rootHBBlock A e N hN L R q a b 1 - 6 * rootHBBlock A e N hN L R q a b 2 +
        4 * rootHBBlock A e N hN L R q a b 3 - rootHBBlock A e N hN L R q a b 4)

/-- The full actual signed remainder is an exact finite root-class and HB-factor block sum. -/
theorem mangoldtDistributionRemainder_eq_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (mangoldtDistributionRemainder A e N hN L R : ℂ) =
      ∑ q ∈ actualCarrier A e N hN L R, (actualCoefficient A e N hN L R q : ℂ) *
        (rootHBExpansion A e N hN L R q - (LinearSieve.primeDensity q : ℂ) * rootHBExpansion A e N hN L R 1) := by
  unfold mangoldtDistributionRemainder distributionTest
  rw [← rootTestMass_one A e N hN L R, complex_finset_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    rootTestMass_mangoldt_HB_dyadic, rootTestMass_mangoldt_HB_dyadic]
  rfl

end

end Erdos287.PairPrimeMoment
