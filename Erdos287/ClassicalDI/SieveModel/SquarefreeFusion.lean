import Erdos287.ClassicalDI.SieveModel.FusedSupport
import Erdos287.RootDistributionReduction.SquarefreeFusion

namespace Erdos287.ClassicalDI.SieveModel

noncomputable section

open Finset LinearSieve SinglePrimeMoment Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem smallPrimeCoefficient_squarefree (W y : ℕ) (a N : ℝ) {d : ℕ}
    (hd : KernelData.Coefficients.smallPrimeCoefficient W y a N d ≠ 0) : Squarefree d := by
  unfold KernelData.Coefficients.smallPrimeCoefficient at hd
  split_ifs at hd
  · have hmu := (mul_ne_zero_iff.mp hd).1
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    exact_mod_cast hmu
  · exact (hd rfl).elim

theorem rhoExpandedCoefficient_squarefree (W y : ℕ) (a N : ℝ) {d : ℕ}
    (hd : ClassicalDI.FactorableUpper.rhoExpandedCoefficient W y a N d ≠ 0) : Squarefree d := by
  have hr : BoundingSieve.lambdaSquared (KernelData.Coefficients.smallPrimeCoefficient W y a N) d ≠ 0 :=
    Complex.ofReal_ne_zero.mp hd
  unfold BoundingSieve.lambdaSquared at hr
  obtain ⟨r, hr, ht⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨s, hs, ht⟩ := exists_ne_zero_of_sum_ne_zero ht
  split_ifs at ht with heq
  · obtain ⟨hr0, hs0⟩ := mul_ne_zero_iff.mp ht
    exact heq ▸ squarefree_lcm (smallPrimeCoefficient_squarefree W y a N hr0)
      (smallPrimeCoefficient_squarefree W y a N hs0)
  · exact (ht rfl).elim

theorem complexCoefficient_mem_carrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {q : ℕ}
    (hq : complexCoefficient A e N hN L R q ≠ 0) : q ∈ actualCarrier A e N hN L R := by
  rw [complexCoefficient_apply] at hq
  exact twoStageCoefficient_support (smallStageSieve A e N hN L R) (largeStagePrimes N)
    (fun _ hp => largeStagePrimes_prime hp) N (primeCutoff N) (largeSieveLevel N)
    (Complex.ofReal_ne_zero.mp hq)

theorem complexCoefficient_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {q : ℕ}
    (hq : complexCoefficient A e N hN L R q ≠ 0) : Squarefree q := by
  have hm := complexCoefficient_mem_carrier A e N hN L R hq
  have hl : Squarefree (largePrimeProduct (largeStagePrimes N)) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr hpr
      change IsRelPrime p r
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (largeStagePrimes_prime hp) (largeStagePrimes_prime hr)).mpr hpr
    · intro p hp
      exact (largeStagePrimes_prime hp).squarefree
  have hp := (Nat.squarefree_mul (stage_products_coprime A e N hN L R)).mpr
    ⟨(smallStageSieve A e N hN L R).prodPrimes_squarefree, hl⟩
  exact hp.squarefree_of_dvd (Nat.dvd_of_mem_divisors hm)

theorem actualRhoTwoStageCoefficient_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) {q : ℕ}
    (hq : actualRhoTwoStageCoefficient A e N hN L R q ≠ 0) : Squarefree q := by
  rw [actualRhoTwoStageCoefficient, ArithmeticFunction.mul_apply] at hq
  obtain ⟨p, hp, ht⟩ := exists_ne_zero_of_sum_ne_zero hq
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp ht
  have hc := (rho_coprime_twoStage_support A e N hN L R hr hl).symm
  have hs := (Nat.squarefree_mul hc).mpr ⟨complexCoefficient_squarefree A e N hN L R hl,
    rhoExpandedCoefficient_squarefree _ _ _ _ hr⟩
  exact (Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ hs

end
end Erdos287.ClassicalDI.SieveModel
