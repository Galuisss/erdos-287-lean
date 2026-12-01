import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.PairPrimeMoment.Sequence
import Erdos287.LinearSieve.FiniteWeight
import Erdos287.ClassicalDI.FactorableUpper.Family

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def sourceWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (r : ℕ) : ℝ :=
  if r ≡ 0 [MOD modulus A] then
    A.maynardWeight (jointSmallCoefficients A e N hN) r * A.primeIndicator (e (.inl 0)) r else 0

theorem sourceWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (r : ℕ) :
    0 ≤ sourceWeight A e N hN r := by
  unfold sourceWeight
  split_ifs
  · exact mul_nonneg (A.maynardWeight_nonneg _ _) (A.primeIndicator_nonneg _ _)
  · exact le_rfl

def sourceMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) : ℝ :=
  ∑ r ∈ Ioc L R, sourceWeight A e N hN r

def sequenceWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R m : ℕ) : ℝ :=
  ∑ r ∈ Ioc L R, if A.primeForm (e (.inl 1)) r = m then sourceWeight A e N hN r else 0

theorem sequenceWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R m : ℕ) :
    0 ≤ sequenceWeight A e N hN L R m := by
  exact sum_nonneg fun r _ => by
    split_ifs
    · exact sourceWeight_nonneg A e N hN r
    · exact le_rfl

def smallStageSieve {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : BoundingSieve :=
  Selberg.primeSieve (PairPrimeMoment.smallStagePrimes N)
    (fun _ hp => PairPrimeMoment.smallStagePrimes_prime hp)
    (fun _ hp => PairPrimeMoment.smallStagePrimes_odd_M26 (Threshold.legacy_quarter_le hN) hp)
    ((Ioc L R).image (A.primeForm (e (.inl 1))))
    (sequenceWeight A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R)
    (sequenceWeight_nonneg A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R)
    (sourceMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R)

def largeSieveLevel (N : ℝ) : ℝ := ClassicalDI.FactorableUpper.largeRosserLevel N

def actualCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ArithmeticFunction ℝ :=
  twoStageCoefficient (smallStageSieve A e N hN L R) N (PairPrimeMoment.largeStagePrimes N)
    (PairPrimeMoment.primeCutoff N) (largeSieveLevel N)

def actualCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : Finset ℕ :=
  twoStageCarrier (smallStageSieve A e N hN L R) (PairPrimeMoment.largeStagePrimes N)

def actualUpperWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R m : ℕ) : ℝ :=
  twoStageWeight (smallStageSieve A e N hN L R) N (PairPrimeMoment.largeStagePrimes N)
    (PairPrimeMoment.primeCutoff N) (largeSieveLevel N) m

def actualMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q * primeDensity q

theorem stage_products_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (smallStageSieve A e N hN L R).prodPrimes.Coprime
      (largePrimeProduct (PairPrimeMoment.largeStagePrimes N)) := by
  change (∏ p ∈ PairPrimeMoment.smallStagePrimes N, p).Coprime
    (∏ p ∈ PairPrimeMoment.largeStagePrimes N, p)
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply (Nat.coprime_primes (PairPrimeMoment.smallStagePrimes_prime hp)
    (PairPrimeMoment.largeStagePrimes_prime hq)).mpr
  have hlt := (mem_filter.mp hp).2
  have hge := (mem_filter.mp hq).2
  intro heq
  rw [heq] at hlt
  exact (not_lt_of_ge hge) hlt

theorem actualCarrier_pos {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : q ∈ actualCarrier A e N hN L R) : 0 < q :=
  Nat.pos_of_mem_divisors hq

theorem actualUpperWeight_expansion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {m : ℕ} (hm : 0 < m) :
    actualUpperWeight A e N hN L R m =
      ∑ q ∈ actualCarrier A e N hN L R, if q ∣ m then actualCoefficient A e N hN L R q else 0 := by
  have heq := sum_divisors_twoStageCoefficient (smallStageSieve A e N hN L R)
    (PairPrimeMoment.largeStagePrimes N) (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp)
    N (PairPrimeMoment.primeCutoff N) (largeSieveLevel N)
    (stage_products_coprime A e N hN L R) m hm
  change (∑ q ∈ m.divisors, actualCoefficient A e N hN L R q) = actualUpperWeight A e N hN L R m at heq
  rw [← heq]
  exact sum_divisors_eq_carrier_indicator _ _
    (fun q hq => twoStageCoefficient_support _ _ (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp) _ _ _ hq)
    (fun q hq => (actualCarrier_pos A e N hN L R hq).ne') m hm.ne'

def rootClassMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R q : ℕ) : ℝ :=
  ∑ a ∈ PairPrimeMoment.rootClasses A (e (.inl 1)) q,
    ∑ r ∈ Ioc L R, if r ≡ a [MOD q] then sourceWeight A e N hN r else 0

def divisibilityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R q : ℕ) : ℝ :=
  ∑ r ∈ Ioc L R, if q ∣ A.primeForm (e (.inl 1)) r then sourceWeight A e N hN r else 0

theorem rootClassMass_eq_divisibilityMass {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ)
    {q : ℕ} (hq : 0 < q) : rootClassMass A e N hN L R q = divisibilityMass A e N hN L R q := by
  classical
  unfold rootClassMass divisibilityMass
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  by_cases hdiv : q ∣ A.primeForm (e (.inl 1)) r
  · rw [if_pos hdiv]
    have hroot : r % q ∈ PairPrimeMoment.rootClasses A (e (.inl 1)) q := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hq), ?_⟩
      exact ((PairPrimeMoment.primeForm_modEq A _ (Nat.mod_modEq r q)).dvd_iff dvd_rfl).mpr hdiv
    rw [sum_eq_single (r % q)]
    · rw [if_pos (Nat.mod_modEq r q).symm]
    · intro a ha hne
      apply ite_eq_right
      intro hm
      have ha_lt := mem_range.mp (mem_filter.mp ha).1
      exact hne ((Nat.mod_eq_of_modEq hm ha_lt).symm)
    · exact fun hn => (hn hroot).elim
  · rw [if_neg hdiv]
    apply sum_eq_zero
    intro a ha
    apply ite_eq_right
    intro hm
    exact hdiv (((PairPrimeMoment.primeForm_modEq A _ hm).dvd_iff dvd_rfl).mpr (mem_filter.mp ha).2)

def rootClassRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R q : ℕ) : ℝ :=
  rootClassMass A e N hN L R q - primeDensity q * sourceMass A e N hN L R

/-- The actual finite signed distribution functional of the 145-group sieve. -/
def D1 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q *
    rootClassRemainder A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R q

def PairRootDistribution : Prop :=
  ∀ (A : IntegerTemplate sieveDimension), A.modulus ≤ 2 ^ (sieveDimension ^ 10) →
    ∀ (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N),
    ∀ (i j : Fin sieveDimension) (hij : i ≠ j),
      |D1 A (SieveModelIntegral.twoMarkedEquiv i j hij) N hN
        (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N)| ≤
          momentError * pairReference A N

end

end Erdos287.ClassicalDI.SieveModel
