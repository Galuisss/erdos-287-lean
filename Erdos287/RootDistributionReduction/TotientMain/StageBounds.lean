import Erdos287.RootDistributionReduction.TotientMain.CutoffBudget
import Erdos287.RootDistributionReduction.CoefficientBound
import Erdos287.RootDistributionReduction.RhoFusion
import Erdos287.WeightedBV.DivisorMean

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment MaynardSieve Finset

theorem coefficient_totient_mass_le (f : ArithmeticFunction ℂ) (Q : Finset ℕ) (r : ℕ)
    {N : ℝ} (hN : 1 ≤ N) (hnorm : ∀ q, ‖f q‖ ≤ (q.divisors.card : ℝ) ^ r)
    (hsupp : ∀ q, f q ≠ 0 → (q : ℝ) ≤ N) :
    (∑ q ∈ Q, ‖f q‖ / q.totient) ≤ (1 + Real.log N) ^ (2 ^ (r + 1)) := by
  classical
  let S := Q.filter fun q ↦ f q ≠ 0
  have he : (∑ q ∈ Q, ‖f q‖ / q.totient) = ∑ q ∈ S, ‖f q‖ / q.totient := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have hz : f q = 0 := by by_contra hh; exact hn (mem_filter.mpr ⟨hq, hh⟩)
    rw [hz, norm_zero, zero_div]
  have hsub : S ⊆ Icc 1 ⌊N⌋₊ := by
    intro q hq
    have hh := (mem_filter.mp hq).2
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun hz ↦ hh (hz ▸ f.map_zero)), Nat.le_floor (hsupp q hh)⟩
  have hQ1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hN)
  have hlog : Real.log (⌊N⌋₊ : ℝ) ≤ Real.log N := Real.log_le_log
    (by exact_mod_cast (show 0 < ⌊N⌋₊ by omega)) (Nat.floor_le (by linarith))
  calc
    _ = _ := he
    _ ≤ ∑ q ∈ S, (q.divisors.card : ℝ) ^ r / q.totient := sum_le_sum fun q hq ↦
      div_le_div_of_nonneg_right (hnorm q) (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ Icc 1 ⌊N⌋₊, (q.divisors.card : ℝ) ^ r / q.totient :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ (1 + Real.log (⌊N⌋₊ : ℝ)) ^ (2 ^ (r + 1)) := WeightedBV.sum_divisor_pow_div_totient_le r _
    _ ≤ _ := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg ⌊N⌋₊])
      (by linarith) _

attribute [local irreducible] sieveDimension M26

theorem actualTwoStage_prime_factors_large {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) {q : ℕ} (hq : actualTwoStageComplexCoefficient A e N hN L R q ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) : rhoPrimeCutoff N < p := by
  have hqreal : actualCoefficient A e N hN L R q ≠ 0 := by
    rw [actualTwoStageComplexCoefficient_apply] at hq
    exact Complex.ofReal_ne_zero.mp hq
  have hqdiv := LinearSieve.twoStageCoefficient_support (smallStageSieve A e N hN L R)
    (largeStagePrimes N) (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N) hqreal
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

theorem actualTwoStage_coprime_preSieve_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualTwoStageComplexCoefficient A e N hN L R q ≠ 0) :
    q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) := by
  apply Nat.coprime_of_dvd'
  intro p hp hpq hpW
  have hlarge := actualTwoStage_prime_factors_large A e N hN L R hq hp hpq
  have hpSmall := Nat.le_of_dvd (preSieveModulus_pos _ _) hpW
  exact ((not_lt_of_ge (hpSmall.trans (preSieveModulus_le_rhoPrimeCutoff_M26 A hD hN))) hlarge).elim

theorem actualTwoStage_totient_mass_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) :
    (∑ q ∈ actualCarrier A e N hN L R, ‖actualTwoStageComplexCoefficient A e N hN L R q‖ / q.totient) ≤
      (1 + Real.log N) ^ 16 := by
  apply coefficient_totient_mass_le _ _ 3 (one_lt_of_M26_quarter_le hN).le
  · intro q
    rw [actualTwoStageComplexCoefficient_apply, Complex.norm_real, Real.norm_eq_abs]
    exact actualCoefficient_divisor_bound_M26 A e N hN L R q
  · intro q hq
    have hreal : actualCoefficient A e N hN L R q ≠ 0 := by
      rw [actualTwoStageComplexCoefficient_apply] at hq
      exact Complex.ofReal_ne_zero.mp hq
    exact (actualCoefficient_support_scale A e N hN L R hreal).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by norm_num [DispersionExponents.sieveLevel] : DispersionExponents.sieveLevel ≤ 1)).trans_eq (Real.rpow_one _))

theorem actualRho_totient_mass_M26 (A : IntegerTemplate sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Q : Finset ℕ) :
    (∑ q ∈ Q, ‖actualRhoCoefficient A N q‖ / q.totient) ≤ (1 + Real.log N) ^ 8 := by
  apply coefficient_totient_mass_le _ _ 2 (one_lt_of_M26_quarter_le hN).le
  · exact rhoExpandedCoefficient_norm _ _ _ _
  · intro q hq
    exact (rhoExpandedCoefficient_support _ _ (by norm_num [sieveDelta]) (one_lt_of_M26_quarter_le hN) hq).2.1.trans
      ((Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by norm_num [sieveDelta] : 4 * sieveDelta ^ 2 ≤ 1)).trans_eq (Real.rpow_one _))

end

end Erdos287.PairPrimeMoment.TotientMain
