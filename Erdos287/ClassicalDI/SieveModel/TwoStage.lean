import Erdos287.ClassicalDI.SieveModel.Distribution
import Erdos287.PairPrimeMoment.PrimeSupport

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def twoStageMoment {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ r ∈ Ioc L R,
    sourceWeight A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) r *
      actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r)

theorem actualMain_eq_twoStageMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    actualMain A e N hN L R =
      twoStageMain (smallStageSieve A e N hN L R) N (PairPrimeMoment.largeStagePrimes N)
        (PairPrimeMoment.primeCutoff N) (largeSieveLevel N) :=
  twoStageCoefficient_primeDensity_main _ _ (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp)
    _ _ _ (stage_products_coprime A e N hN L R)
    (fun p hp => Selberg.primeDensity_prime (Nat.prime_of_mem_primeFactors hp))

theorem twoStageMoment_eq_rootClasses {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    twoStageMoment A e N hN L R =
      ∑ q ∈ actualCarrier A e N hN L R, actualCoefficient A e N hN L R q *
        rootClassMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R q := by
  unfold twoStageMoment
  have hm (r : ℕ) : 0 < A.primeForm (e (.inl 1)) r :=
    (Nat.zero_le r).trans_lt (SinglePrimeMoment.primeForm_gt_variable A (e (.inl 1)) r)
  simp_rw [actualUpperWeight_expansion A e N hN L R (hm _), Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [rootClassMass_eq_divisibilityMass A e N _ L R (actualCarrier_pos A e N hN L R hq)]
  unfold divisibilityMass
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hdiv : q ∣ A.primeForm (e (.inl 1)) r <;>
    simp only [hdiv, ite_true, ite_false, mul_zero] <;> ring

theorem twoStageMoment_eq_main_add_D1 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    twoStageMoment A e N hN L R =
      sourceMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R *
        actualMain A e N hN L R + D1 A e N hN L R := by
  rw [twoStageMoment_eq_rootClasses]
  unfold actualMain D1 rootClassRemainder
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  ring

theorem jointSmall_weight_eq_at_pair_primes {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {r : ℕ} (hr : N ≤ r)
    (hp : (A.primeForm (e (.inl 0)) r).Prime) (hq : (A.primeForm (e (.inl 1)) r).Prime) :
    A.maynardWeight
      (jointSmallCoefficients A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r =
      A.maynardWeight (coefficients N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r := by
  have hNold := Threshold.legacy_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hNold
  have hylt : (SinglePrimeMoment.rhoPrimeCutoff N : ℝ) < N :=
    (PairPrimeMoment.rhoPrimeCutoff_large_M26 hNold).2.trans
      ((Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (1 / (10 : ℝ) ^ 18) < 1)).trans_eq
        (Real.rpow_one N))
  have hqgt : N < (A.primeForm (e (.inl 1)) r : ℝ) :=
    hr.trans_lt (by exact_mod_cast SinglePrimeMoment.primeForm_gt_variable A (e (.inl 1)) r)
  have hcoords (d : Fin sieveDimension → ℕ) (hd : d ∈ (coefficients N hN1).support)
      (i : Fin sieveDimension) : (d i : ℝ) ≤ N ^ δ := by
    obtain ⟨hp, hb⟩ := coefficients_support hN1 hd
    have hprod : 0 < ∏ j, d j := Finset.prod_pos (fun j _ => hp j)
    exact (by exact_mod_cast (Nat.le_of_dvd hprod (dvd_prod_of_mem (fun j => d j) (mem_univ i))) :
      (d i : ℝ) ≤ (∏ j, d j : ℕ)).trans hb
  have hh := jointProduct_weight_eq_at_pair_primes A e (coefficients N hN1)
    (KernelData.Coefficients.smallPrimeCoefficients (modulus A) (SinglePrimeMoment.rhoPrimeCutoff N)
      (δ ^ 2) N (by norm_num [δ]) hN1) r (N ^ δ) hcoords hp hq
    (SinglePrimeMoment.primeForm_gt_support_scale A _ hN1 (by norm_num [δ]) hr)
    (SinglePrimeMoment.primeForm_gt_support_scale A _ hN1 (by norm_num [δ]) hr)
    (KernelData.Coefficients.smallPrimeCoefficient_one _ _ (by norm_num [δ]) _)
    (KernelData.Coefficients.smallPrimeCoefficient_prime_gt hq (by exact_mod_cast hylt.trans hqgt) _ _)
  simpa only [jointSmallCoefficients, markedCoefficients] using hh

theorem actualUpperWeight_prime_majorant {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {m : ℕ} (hm : m.Prime) (hNm : N < m) : 1 ≤ actualUpperWeight A e N hN L R m := by
  have hNold := Threshold.legacy_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hNold
  have hcop_one (p : ℕ) (hp : p ∈ PairPrimeMoment.siftingPrimes N) : m.Coprime p := by
    apply (Nat.coprime_primes hm (PairPrimeMoment.mem_siftingPrimes.mp hp).2.2).mpr
    have hpz : (p : ℝ) < N ^ (1 / 4 : ℝ) :=
      Nat.lt_ceil.mp (PairPrimeMoment.mem_siftingPrimes.mp hp).2.1
    have hzN : N ^ (1 / 4 : ℝ) < N :=
      (Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (1 / 4 : ℝ) < 1)).trans_eq (Real.rpow_one N)
    intro hmp
    have hh : (m : ℝ) < m := by simpa only [hmp] using hpz.trans (hzN.trans hNm)
    exact lt_irrefl _ hh
  have hsmall : m.Coprime (smallStageSieve A e N hN L R).prodPrimes :=
    Nat.coprime_prod_right_iff.mpr (fun p hp => hcop_one p (mem_filter.mp hp).1)
  have hbig : m.Coprime (largePrimeProduct (PairPrimeMoment.largeStagePrimes N)) :=
    Nat.coprime_prod_right_iff.mpr (fun p hp => hcop_one p (mem_filter.mp hp).1)
  have hcop := hsmall.mul_right hbig
  have hR := (Selberg.smallPrime_scales_M26 hNold).1
  have hh := twoStageWeight_majorant (smallStageSieve A e N hN L R) (PairPrimeMoment.largeStagePrimes N)
    (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp) N (PairPrimeMoment.primeCutoff N)
    (largeSieveLevel N) (by omega) m hm.pos
  rw [ite_eq_left hcop] at hh
  exact hh

theorem pairWindowMoment_le_twoStageMoment {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) :
    A.pairPrimeMoment (Ioc L R) (weight A N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
      (e (.inl 0)) (e (.inl 1)) ≤ twoStageMoment A e N hN L R := by
  unfold IntegerTemplate.pairPrimeMoment twoStageMoment
  apply sum_le_sum
  intro r hr
  have hrN : N ≤ r := hNL.trans (by exact_mod_cast (mem_Ioc.mp hr).1.le)
  by_cases hw : r ≡ 0 [MOD modulus A]
  · simp only [weight, sourceWeight, hw, ite_true]
    by_cases hp : (A.primeForm (e (.inl 0)) r).Prime
    · by_cases hq : (A.primeForm (e (.inl 1)) r).Prime
      · simp only [IntegerTemplate.primeIndicator, hp, hq, ite_true, mul_one]
        rw [jointSmall_weight_eq_at_pair_primes A e hN hrN hp hq]
        have hNm : N < (A.primeForm (e (.inl 1)) r : ℝ) :=
          hrN.trans_lt (by exact_mod_cast SinglePrimeMoment.primeForm_gt_variable A (e (.inl 1)) r)
        exact le_mul_of_one_le_right (A.maynardWeight_nonneg _ _)
          (actualUpperWeight_prime_majorant A e N hN L R hq hNm)
      · simp only [IntegerTemplate.primeIndicator, hp, hq, ite_true, ite_false, mul_zero, mul_one]
        exact mul_nonneg (A.maynardWeight_nonneg _ _) (twoStageWeight_nonneg _ _ _ _ _ _)
    · simp only [IntegerTemplate.primeIndicator, hp, ite_false, zero_mul, mul_zero, le_refl]
  · simp only [weight, sourceWeight, hw, ite_false, zero_mul, le_refl]

theorem pairWindowMoment_bound_of_D1 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L)
    (hmain : sourceMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) L R *
      actualMain A e N hN L R ≤ (2 / bs + 3 / 10000) * reference A N L R)
    (hdist : |D1 A e N hN L R| ≤ momentError * reference A N L R) :
    A.pairPrimeMoment (Ioc L R) (weight A N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))
      (e (.inl 0)) (e (.inl 1)) ≤ (2 / bs + 3 / 10000 + momentError) * reference A N L R := by
  apply (pairWindowMoment_le_twoStageMoment A e N hN L R hNL).trans
  rw [twoStageMoment_eq_main_add_D1]
  exact (add_le_add hmain ((le_abs_self _).trans hdist)).trans_eq (by ring)

end

end Erdos287.ClassicalDI.SieveModel
