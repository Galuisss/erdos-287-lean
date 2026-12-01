import Erdos287.ClassicalDI.SieveModel.MainTerm
import Erdos287.RootDistributionReduction.MangoldtReduction

namespace Erdos287.ClassicalDI.NonSpectral

noncomputable section

open SinglePrimeMoment SieveModel LinearSieve
open Erdos287.PairPrimeMoment (largeStagePrimes largeStagePrimes_prime largeStagePrimes_odd_M26 primeCutoff lastSiftingPrime)

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualMain_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    0 ≤ actualMain A e N hN L R := by
  let S := smallStageSieve A e N hN L R
  have hR : 1 ≤ Selberg.smallPrimeLevel N := by have := (Selberg.smallPrime_scales_M26 (Threshold.legacy_quarter_le hN)).1; omega
  have hsmall : 0 ≤ ∑ d ∈ S.prodPrimes.divisors, Selberg.expandedCoefficient S (Selberg.smallPrimeLevel N) d * S.nu d := by
    rw [Selberg.expandedCoefficient_main S hR]
    exact div_nonneg (by norm_num) (Selberg.truncatedSelbergDenominator_pos S hR).le
  have hbounds := Chen.LinearSieve.rosserEval_bounds (largeStagePrimes N) LinearSieve.primeDensity
    (fun p hp ↦ ⟨(LinearSieve.primeDensity_bounds (largeStagePrimes_prime hp) (largeStagePrimes_odd_M26 (Threshold.legacy_quarter_le hN) hp)).1,
      (LinearSieve.primeDensity_bounds (largeStagePrimes_prime hp) (largeStagePrimes_odd_M26 (Threshold.legacy_quarter_le hN) hp)).2.le⟩)
    (primeCutoff N) (largeSieveLevel N)
  have hV := LinearSieve.primeDensity_sieveProduct_pos (largeStagePrimes N) (fun _ hp ↦ largeStagePrimes_prime hp)
    (fun _ hp ↦ largeStagePrimes_odd_M26 (Threshold.legacy_quarter_le hN) hp) (primeCutoff N)
  rw [actualMain_eq_twoStageMain, LinearSieve.twoStageMain_eq_product]
  exact mul_nonneg hsmall (hV.le.trans hbounds.2)

theorem actualMain_abs_le_four {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    |actualMain A e N hN L R| ≤ 4 := by
  have hy := (rhoPrimeCutoff_bounds_M26 (Threshold.legacy_quarter_le hN)).1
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
  have hF0 : 0 ≤ upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6 := by
    rw [upperLinearSieveFunction_initial_calibrated _ (by norm_num [bs])
      (by norm_num [bs])]
    norm_num [bs]
    positivity
  rw [abs_of_nonneg (actualMain_nonneg A e N hN L R)]
  apply (actualMain_bound A e N hN L R).trans
  apply (mul_le_mul_of_nonneg_right hV hF0).trans
  have hF := ClassicalDI.FactorableUpper.upper_sieve_parameter_le_three
  norm_num [bs] at hF ⊢
  linarith only [hF]


end
end Erdos287.ClassicalDI.NonSpectral
