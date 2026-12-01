import Erdos287.ClassicalDI.SieveModel.CoefficientCast
import Erdos287.ClassicalDI.SieveModel.TwoStage
import Erdos287.ClassicalDI.SieveModel.DivisorPolynomial
import Erdos287.ClassicalDI.FactorableUpper.Rho
import Erdos287.RootDistributionReduction.RhoFusion

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def actualRhoCoefficient (A : IntegerTemplate sieveDimension) (N : ℝ) : ArithmeticFunction ℂ :=
  ClassicalDI.FactorableUpper.rhoExpandedCoefficient (modulus A) (rhoPrimeCutoff N) (δ ^ 2) N

def actualRhoTwoStageCoefficient {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ArithmeticFunction ℂ :=
  complexCoefficient A e N hN L R * actualRhoCoefficient A N

theorem rho_coprime_twoStage_support {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {r q : ℕ}
    (hr : actualRhoCoefficient A N r ≠ 0) (hq : complexCoefficient A e N hN L R q ≠ 0) :
    r.Coprime q := by
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  obtain ⟨hrpos, hrN, hrW, hrprime⟩ := ClassicalDI.FactorableUpper.rhoExpandedCoefficient_support _ _
    (by norm_num [δ]) hN1 hr
  have hqreal : actualCoefficient A e N hN L R q ≠ 0 := by
    rw [complexCoefficient_apply] at hq
    exact Complex.ofReal_ne_zero.mp hq
  have hqdiv := twoStageCoefficient_support (smallStageSieve A e N hN L R) (PairPrimeMoment.largeStagePrimes N)
    (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp) N (PairPrimeMoment.primeCutoff N) (largeSieveLevel N) hqreal
  have hprime (p : ℕ) (hp : p ∈ PairPrimeMoment.siftingPrimes N) : r.Coprime p := by
    have hpP := (PairPrimeMoment.mem_siftingPrimes.mp hp).2.2
    apply Nat.coprime_comm.mpr
    apply hpP.coprime_iff_not_dvd.mpr
    intro hpr
    have hpf : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP, hpr, hrpos.ne'⟩
    exact (not_le_of_gt (PairPrimeMoment.mem_siftingPrimes.mp hp).1) (hrprime p hpf)
  have hsmall : r.Coprime (smallStageSieve A e N hN L R).prodPrimes :=
    Nat.coprime_prod_right_iff.mpr (fun p hp => hprime p (mem_filter.mp hp).1)
  have hlarge : r.Coprime (largePrimeProduct (PairPrimeMoment.largeStagePrimes N)) :=
    Nat.coprime_prod_right_iff.mpr (fun p hp => hprime p (mem_filter.mp hp).1)
  exact Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hqdiv) (hsmall.mul_right hlarge)

theorem complexCoefficient_divisor_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ q ∈ m.divisors, complexCoefficient A e N hN L R q) = (actualUpperWeight A e N hN L R m : ℂ) := by
  simp_rw [complexCoefficient_apply]
  rw [← Complex.ofReal_sum]
  congr 1
  exact sum_divisors_twoStageCoefficient (smallStageSieve A e N hN L R) (PairPrimeMoment.largeStagePrimes N)
    (fun _ hp => PairPrimeMoment.largeStagePrimes_prime hp) N (PairPrimeMoment.primeCutoff N) (largeSieveLevel N)
    (stage_products_coprime A e N hN L R) m hm

theorem actualRhoTwoStageCoefficient_divisor_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ q ∈ m.divisors, actualRhoTwoStageCoefficient A e N hN L R q) =
      (actualUpperWeight A e N hN L R m : ℂ) *
        (KernelData.Coefficients.smallPrimeSquareWeight (modulus A) (rhoPrimeCutoff N) (δ ^ 2) N m : ℂ) := by
  rw [actualRhoTwoStageCoefficient, sum_divisors_convolution_of_coprime_support _ _
    (fun q hq r hr => (rho_coprime_twoStage_support A e N hN L R hr hq).symm),
    complexCoefficient_divisor_sum A e N hN L R hm]
  rw [actualRhoCoefficient, ClassicalDI.FactorableUpper.rhoExpandedCoefficient_divisor_sum]

/-- The new small coordinate and the genuine upper weight form the same fused coefficient. -/
theorem joint_twoStage_weight_eq_retained_fused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ) :
    ((A.maynardWeight (jointSmallCoefficients A e N
      (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r *
        actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r) : ℝ) : ℂ) =
      (retainedDivisorSum A e (SieveModel.markedCoefficients e N
        (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) r : ℂ) ^ 2 *
        ∑ q ∈ (A.primeForm (e (.inl 1)) r).divisors, actualRhoTwoStageCoefficient A e N hN L R q := by
  have hm : 0 < A.primeForm (e (.inl 1)) r :=
    (Nat.zero_le r).trans_lt (primeForm_gt_variable A (e (.inl 1)) r)
  rw [actualRhoTwoStageCoefficient_divisor_sum A e N hN L R hm,
    jointSmallCoefficients, jointProduct_maynardWeight, divisorPolynomial_eq_divisor_sum _ hm.ne']
  simp only [KernelData.Coefficients.smallPrimeCoefficients_apply,
    KernelData.Coefficients.smallPrimeSquareWeight, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end

end Erdos287.ClassicalDI.SieveModel
