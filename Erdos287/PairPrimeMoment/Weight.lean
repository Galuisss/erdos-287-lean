import Erdos287.PairPrimeMoment.TwoStageMain
import Erdos287.PairPrimeMoment.PrimeSupport
import Erdos287.LinearSieve.FiniteWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients LinearSieve

attribute [local irreducible] sieveDimension M26

def actualCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    ArithmeticFunction ℝ :=
  twoStageCoefficient (smallStageSieve A e N hN L R) N (largeStagePrimes N) (primeCutoff N) (largeSieveLevel N)

def actualCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : Finset ℕ :=
  twoStageCarrier (smallStageSieve A e N hN L R) (largeStagePrimes N)

def actualUpperWeight {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R m : ℕ) : ℝ :=
  twoStageWeight (smallStageSieve A e N hN L R) N (largeStagePrimes N) (primeCutoff N) (largeSieveLevel N) m

theorem stage_products_coprime {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (smallStageSieve A e N hN L R).prodPrimes.Coprime (largePrimeProduct (largeStagePrimes N)) := by
  change (∏ p ∈ smallStagePrimes N, p).Coprime (∏ p ∈ largeStagePrimes N, p)
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply (Nat.coprime_primes (smallStagePrimes_prime hp) (largeStagePrimes_prime hq)).mpr
  have hlt := (Finset.mem_filter.mp hp).2
  have hge := (Finset.mem_filter.mp hq).2
  intro heq
  rw [heq] at hlt
  exact (not_lt_of_ge hge) hlt

theorem actualCarrier_pos {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : q ∈ actualCarrier A e N hN L R) : 0 < q :=
  Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hq)
    (Nat.mul_pos (Nat.pos_of_ne_zero (smallStageSieve A e N hN L R).prodPrimes_ne_zero)
      (largePrimeProduct_pos _ (fun _ hp ↦ largeStagePrimes_prime hp)))

theorem actualUpperWeight_nonneg {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R m : ℕ) :
    0 ≤ actualUpperWeight A e N hN L R m := twoStageWeight_nonneg _ _ _ _ _ _

theorem actualUpperWeight_expansion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : 0 < m) :
    actualUpperWeight A e N hN L R m =
      ∑ q ∈ actualCarrier A e N hN L R, if q ∣ m then actualCoefficient A e N hN L R q else 0 := by
  have heq := sum_divisors_twoStageCoefficient (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N)
    (stage_products_coprime A e N hN L R) m hm
  change (∑ q ∈ m.divisors, actualCoefficient A e N hN L R q) = actualUpperWeight A e N hN L R m at heq
  rw [← heq]
  exact sum_divisors_eq_carrier_indicator _ _
    (fun q hq ↦ twoStageCoefficient_support _ _ (fun _ hp ↦ largeStagePrimes_prime hp) _ _ _ hq)
    (fun q hq ↦ (actualCarrier_pos A e N hN L R hq).ne') m hm.ne'

theorem actualCoefficient_main {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q * LinearSieve.primeDensity q) =
      actualTwoStageMain A e N hN L R :=
  twoStageCoefficient_primeDensity_main _ _ (fun _ hp ↦ largeStagePrimes_prime hp) _ _ _
    (stage_products_coprime A e N hN L R)
    (fun p hp ↦ Selberg.primeDensity_prime (Nat.prime_of_mem_primeFactors hp))

theorem actualUpperWeight_prime_majorant {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : m.Prime) (hNm : N < m) : 1 ≤ actualUpperWeight A e N hN L R m := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hcop_one (p : ℕ) (hp : p ∈ siftingPrimes N) : m.Coprime p := by
    apply (Nat.coprime_primes hm (mem_siftingPrimes.mp hp).2.2).mpr
    have hpz : (p : ℝ) < N ^ (1 / 4 : ℝ) := Nat.lt_ceil.mp (mem_siftingPrimes.mp hp).2.1
    have hzN : N ^ (1 / 4 : ℝ) < N :=
      (Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (1 / 4 : ℝ) < 1)).trans_eq (Real.rpow_one N)
    intro hmp
    have hh : (m : ℝ) < m := by simpa only [hmp] using hpz.trans (hzN.trans hNm)
    exact lt_irrefl _ hh
  have hsmall : m.Coprime (smallStageSieve A e N hN L R).prodPrimes :=
    Nat.coprime_prod_right_iff.mpr (fun p hp ↦ hcop_one p (Finset.mem_filter.mp hp).1)
  have hbig : m.Coprime (largePrimeProduct (largeStagePrimes N)) :=
    Nat.coprime_prod_right_iff.mpr (fun p hp ↦ hcop_one p (Finset.mem_filter.mp hp).1)
  have hcop := hsmall.mul_right hbig
  have hR := (Selberg.smallPrime_scales_M26 hN).1
  have hh := twoStageWeight_majorant (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp ↦ largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N)
    (by omega) m hm.pos
  rw [ite_eq_left hcop] at hh
  exact hh

end

end Erdos287.PairPrimeMoment
