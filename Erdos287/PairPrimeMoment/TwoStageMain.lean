import Erdos287.PairPrimeMoment.Sequence
import Erdos287.PairPrimeMoment.Normalization

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients KernelIntegrals

def largeSieveLevel (N : ℝ) : ℝ := N ^ (DispersionExponents.sieveLevel - 1 / (10 : ℝ) ^ 7)

def actualTwoStageMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  LinearSieve.twoStageMain (smallStageSieve A e N hN L R) N (largeStagePrimes N) (primeCutoff N) (largeSieveLevel N)

attribute [local irreducible] sieveDimension M26

theorem actual_survivalProduct_eq_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    Selberg.survivalProduct (smallStageSieve A e N hN L R) *
      LinearSieve.sieveProduct (largeStagePrimes N) LinearSieve.primeDensity (primeCutoff N) =
        Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) := by
  have hs : Selberg.survivalProduct (smallStageSieve A e N hN L R) =
      ∏ p ∈ smallStagePrimes N, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [Selberg.survivalProduct, smallStageSieve_primeFactors]
    apply Finset.prod_congr rfl
    intro p hp
    change 1 - Selberg.primeDensity p = _
    rw [Selberg.primeDensity_prime (smallStagePrimes_prime hp)]
  have hl : LinearSieve.sieveProduct (largeStagePrimes N) LinearSieve.primeDensity (primeCutoff N) =
      ∏ p ∈ largeStagePrimes N, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [LinearSieve.sieveProduct_eq_filtered_prod]
    have hf : (largeStagePrimes N).filter (fun p ↦ p < primeCutoff N) = largeStagePrimes N := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      exact (mem_siftingPrimes.mp (Finset.mem_filter.mp hp).1).2.1
    rw [hf]
    apply Finset.prod_congr rfl
    intro p hp
    rw [LinearSieve.primeDensity_prime (largeStagePrimes_prime hp)]
  rw [hs, hl]
  exact stage_primeProduct_split N

theorem actualTwoStageMain_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    actualTwoStageMain A e N hN L R ≤
      Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
        (LinearSieve.upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6) := by
  have hm := LinearSieve.twoStageMain_bound_M26 (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) (fun _ hp ↦ largeStagePrimes_odd_M26 hN hp) hN
    (fun p hp ↦ smallStagePrimes_le_smallSieveCutoff (by rwa [smallStageSieve_primeFactors] at hp))
    (fun p hp ↦ Selberg.primeDensity_prime (Nat.prime_of_mem_primeFactors hp))
    (fun _ hp ↦ largeStagePrimes_middle_le hp)
  change actualTwoStageMain A e N hN L R ≤
    (Selberg.survivalProduct (smallStageSieve A e N hN L R) *
      LinearSieve.sieveProduct (largeStagePrimes N) LinearSieve.primeDensity (primeCutoff N)) * _ at hm
  rw [actual_survivalProduct_eq_interval A e N hN L R] at hm
  exact hm

theorem actual_twoStageMain_normalized_bound_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) :
    smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R * actualTwoStageMain A e N hN L R ≤
      (20000 / 5399 + 3 / 10000 : ℝ) * pairReference A N L R := by
  have hLR : L ≤ R := by
    have hn := pos_of_M26_quarter_le hN
    exact_mod_cast (show (L : ℝ) ≤ R by linarith)
  have hA0 : 0 ≤ smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R :=
    (sieve_smallJointPrimeSum_pos_M26 A e hD hN L R hNL hRN hwindow).le
  have hA := (sieve_smallJointPrime_bounds_M26 A e hD hN L R hNL hRN hwindow).2.2
  have hF : 0 ≤ LinearSieve.upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6 := by
    rw [LinearSieve.upperLinearSieveFunction_initial_calibrated _ (by norm_num [DispersionExponents.sieveLevel])
      (by norm_num [DispersionExponents.sieveLevel])]
    norm_num [DispersionExponents.sieveLevel]
    positivity
  have hV := (Mertens.sieveIntervalProduct_pos (z := lastSiftingPrime N) (rhoPrimeCutoff_bounds_M26 hN).1).le
  calc
    _ ≤ smallJointPrimeSum A e N (one_lt_of_M26_quarter_le hN) L R *
        (Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
        (LinearSieve.upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_left (actualTwoStageMain_bound_M26 A e N hN L R) hA0
    _ ≤ ((1 + momentRelativeError) * smallJointPrimeReference A e N L R) *
        (Mertens.sieveIntervalProduct (rhoPrimeCutoff N) (lastSiftingPrime N) *
        (LinearSieve.upperLinearSieveFunction (4 * DispersionExponents.sieveLevel) + 2 / (10 : ℝ) ^ 6)) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg hV hF)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact smallJointReference_twoStage_bound_M26 A e hD hN L R hLR

end

end Erdos287.PairPrimeMoment
