import Erdos287.ClassicalDI.NonSpectral.Density.CutoffBudget
import Erdos287.ClassicalDI.SieveModel.CoefficientBounds
import Erdos287.ClassicalDI.SieveModel.FusedSupport
import Erdos287.RootDistributionReduction.TotientMain.StageBounds

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open Erdos287.SinglePrimeMoment Finset LinearSieve SieveModel
open Erdos287.PairPrimeMoment
open Erdos287.PairPrimeMoment.TotientMain

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem actualTwoStage_prime_factors_large {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) {q : ℕ} (hq : SieveModel.complexCoefficient A e N hN L R q ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) : rhoPrimeCutoff N < p := by
  have hqreal : SieveModel.actualCoefficient A e N hN L R q ≠ 0 := by
    rw [SieveModel.complexCoefficient_apply] at hq
    exact Complex.ofReal_ne_zero.mp hq
  have hqdiv := LinearSieve.twoStageCoefficient_support (SieveModel.smallStageSieve A e N hN L R)
    (largeStagePrimes N) (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (SieveModel.largeSieveLevel N) hqreal
  have hpProd := hpq.trans (Nat.dvd_of_mem_divisors hqdiv)
  rcases hp.dvd_mul.mp hpProd with hs | hl
  · change p ∣ ∏ r ∈ smallStagePrimes N, r at hs
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hs
    have hrP := smallStagePrimes_prime hr
    have heq : p = r := ((Nat.dvd_prime hrP).mp hpr).resolve_left hp.ne_one
    subst r
    exact (mem_siftingPrimes.mp (mem_filter.mp hr).1).1
  · obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hl
    have hrP := largeStagePrimes_prime hr
    have heq : p = r := ((Nat.dvd_prime hrP).mp hpr).resolve_left hp.ne_one
    subst r
    exact (mem_siftingPrimes.mp (mem_filter.mp hr).1).1

theorem actualTwoStage_coprime_preSieve_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : SieveModel.complexCoefficient A e N hN L R q ≠ 0) :
    q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) := by
  apply Nat.coprime_of_dvd'
  intro p hp hpq hpW
  have hlarge := actualTwoStage_prime_factors_large A e N hN L R hq hp hpq
  have hpSmall := Nat.le_of_dvd (preSieveModulus_pos _ _) hpW
  exact ((not_lt_of_ge (hpSmall.trans (preSieveModulus_le_rhoPrimeCutoff_M0 A hD hN))) hlarge).elim

theorem actualTwoStage_totient_mass_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) :
    (∑ q ∈ SieveModel.actualCarrier A e N hN L R, ‖SieveModel.complexCoefficient A e N hN L R q‖ / q.totient) ≤
      (1 + Real.log N) ^ 16 := by
  apply coefficient_totient_mass_le _ _ 3 (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  · intro q
    rw [SieveModel.complexCoefficient_apply, Complex.norm_real, Real.norm_eq_abs]
    exact SieveModel.actualCoefficient_divisor_bound A e N hN L R q
  · intro q hq
    have hreal : SieveModel.actualCoefficient A e N hN L R q ≠ 0 := by
      rw [SieveModel.complexCoefficient_apply] at hq
      exact Complex.ofReal_ne_zero.mp hq
    exact (SieveModel.complexCoefficient_support_scale A e N hN L R (by
      rw [SieveModel.complexCoefficient_apply]; exact Complex.ofReal_ne_zero.mpr hreal)).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
        (by norm_num [bs] : bs ≤ 1)).trans_eq (Real.rpow_one _))

theorem actualRho_totient_mass_M0 (A : IntegerTemplate sieveDimension)
    (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Q : Finset ℕ) :
    (∑ q ∈ Q, ‖SieveModel.actualRhoCoefficient A N q‖ / q.totient) ≤ (1 + Real.log N) ^ 8 := by
  apply coefficient_totient_mass_le _ _ 2 (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  · exact ClassicalDI.FactorableUpper.rhoExpandedCoefficient_norm _ _ _ _
  · intro q hq
    exact (ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _ (by norm_num [δ]) (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) hq).2.1.trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
        (by norm_num [δ] : 4 * δ ^ 2 ≤ 1)).trans_eq (Real.rpow_one _))


end
end Erdos287.ClassicalDI.NonSpectral.Density
