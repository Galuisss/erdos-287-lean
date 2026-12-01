import Erdos287.ClassicalDI.SieveModel.TwoStage
import Erdos287.ClassicalDI.FactorableUpper.MainTerm

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem smallStageSieve_primeFactors {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (smallStageSieve A e N hN L R).prodPrimes.primeFactors = PairPrimeMoment.smallStagePrimes N :=
  Selberg.primeSieve_primeFactors _ _ _ _ _ _ _

theorem actual_survivalProduct_eq_interval {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    Selberg.survivalProduct (smallStageSieve A e N hN L R) *
      sieveProduct (PairPrimeMoment.largeStagePrimes N) primeDensity (PairPrimeMoment.primeCutoff N) =
        Mertens.sieveIntervalProduct (SinglePrimeMoment.rhoPrimeCutoff N) (PairPrimeMoment.lastSiftingPrime N) := by
  have hs : Selberg.survivalProduct (smallStageSieve A e N hN L R) =
      ∏ p ∈ PairPrimeMoment.smallStagePrimes N, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [Selberg.survivalProduct, smallStageSieve_primeFactors]
    apply prod_congr rfl
    intro p hp
    change 1 - Selberg.primeDensity p = _
    rw [Selberg.primeDensity_prime (PairPrimeMoment.smallStagePrimes_prime hp)]
  have hl : sieveProduct (PairPrimeMoment.largeStagePrimes N) primeDensity (PairPrimeMoment.primeCutoff N) =
      ∏ p ∈ PairPrimeMoment.largeStagePrimes N, (1 - 1 / ((p : ℝ) - 1)) := by
    rw [sieveProduct_eq_filtered_prod]
    have hf : (PairPrimeMoment.largeStagePrimes N).filter (fun p => p < PairPrimeMoment.primeCutoff N) =
        PairPrimeMoment.largeStagePrimes N := by
      apply filter_eq_self.mpr
      intro p hp
      exact (PairPrimeMoment.mem_siftingPrimes.mp (mem_filter.mp hp).1).2.1
    rw [hf]
    apply prod_congr rfl
    intro p hp
    rw [primeDensity_prime (PairPrimeMoment.largeStagePrimes_prime hp)]
  rw [hs, hl]
  exact PairPrimeMoment.stage_primeProduct_split N

theorem actualMain_bound {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    actualMain A e N hN L R ≤
      Mertens.sieveIntervalProduct (SinglePrimeMoment.rhoPrimeCutoff N) (PairPrimeMoment.lastSiftingPrime N) *
        (upperLinearSieveFunction (4 * bs) + 2 / (10 : ℝ) ^ 6) := by
  have hNold := Threshold.legacy_quarter_le hN
  have hm := ClassicalDI.FactorableUpper.twoStageMain_bound (smallStageSieve A e N hN L R)
    (PairPrimeMoment.largeStagePrimes N) (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp)
    (fun _ hp => PairPrimeMoment.largeStagePrimes_odd_M26 hNold hp) hNold
    (fun p hp => PairPrimeMoment.smallStagePrimes_le_smallSieveCutoff
      (by rwa [smallStageSieve_primeFactors] at hp))
    (fun p hp => Selberg.primeDensity_prime (Nat.prime_of_mem_primeFactors hp))
    (fun _ hp => PairPrimeMoment.largeStagePrimes_middle_le hp)
  rw [actualMain_eq_twoStageMain,
    ← actual_survivalProduct_eq_interval A e N hN L R]
  simpa only [largeSieveLevel, ClassicalDI.FactorableUpper.largeRosserLevel,
    PairPrimeMoment.primeCutoff] using hm

end

end Erdos287.ClassicalDI.SieveModel
