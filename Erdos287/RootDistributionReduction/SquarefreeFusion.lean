import Erdos287.RootDistributionReduction.RetainedFamily
import Mathlib.Data.Nat.Squarefree

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients FactorableUpper LinearSieve Finset

theorem squarefree_lcm {r s : ℕ} (hr : Squarefree r) (hs : Squarefree s) : Squarefree (Nat.lcm r s) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hr.ne_zero hs.ne_zero)
  intro p
  rw [Nat.factorization_lcm hr.ne_zero hs.ne_zero]
  exact max_le (hr.natFactorization_le_one p) (hs.natFactorization_le_one p)

theorem smallPrimeCoefficient_squarefree (W y : ℕ) (a N : ℝ) {d : ℕ}
    (hd : BFMCoefficients.smallPrimeCoefficient W y a N d ≠ 0) : Squarefree d := by
  unfold BFMCoefficients.smallPrimeCoefficient at hd
  split_ifs at hd
  · have hmu := (mul_ne_zero_iff.mp hd).1
    apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
    exact_mod_cast hmu
  · exact (hd rfl).elim

theorem rhoExpandedCoefficient_squarefree (W y : ℕ) (a N : ℝ) {d : ℕ}
    (hd : rhoExpandedCoefficient W y a N d ≠ 0) : Squarefree d := by
  have hreal : BoundingSieve.lambdaSquared (BFMCoefficients.smallPrimeCoefficient W y a N) d ≠ 0 :=
    Complex.ofReal_ne_zero.mp hd
  unfold BoundingSieve.lambdaSquared at hreal
  obtain ⟨r, hr, hterm⟩ := exists_ne_zero_of_sum_ne_zero hreal
  obtain ⟨s, hs, hterm⟩ := exists_ne_zero_of_sum_ne_zero hterm
  split_ifs at hterm with heq
  · obtain ⟨hr0, hs0⟩ := mul_ne_zero_iff.mp hterm
    exact heq ▸ squarefree_lcm (smallPrimeCoefficient_squarefree W y a N hr0) (smallPrimeCoefficient_squarefree W y a N hs0)
  · exact (hterm rfl).elim

def squarefreeArithmeticFactor (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun r ↦ if Squarefree r then f r else 0, by split_ifs <;> simp only [ArithmeticFunction.map_zero]⟩

theorem squarefreeArithmeticFactor_apply (f : ArithmeticFunction ℂ) (r : ℕ) :
    squarefreeArithmeticFactor f r = if Squarefree r then f r else 0 := rfl

theorem squarefreeArithmeticFactor_norm (f : ArithmeticFunction ℂ) (r : ℕ) :
    ‖squarefreeArithmeticFactor f r‖ ≤ ‖f r‖ := by
  rw [squarefreeArithmeticFactor_apply]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (f r)

theorem squarefreeArithmeticFactor_support (f : ArithmeticFunction ℂ) {r : ℕ}
    (hr : squarefreeArithmeticFactor f r ≠ 0) : Squarefree r ∧ f r ≠ 0 := by
  rw [squarefreeArithmeticFactor_apply] at hr
  split_ifs at hr with hs
  · exact ⟨hs, hr⟩
  · exact (hr rfl).elim

theorem weightedRemainder_squarefree_support (Q : Finset ℕ) (E : ℕ → ℂ) (w : ArithmeticFunction ℂ)
    (hw : ∀ q, w q ≠ 0 → Squarefree q) :
    weightedRemainder Q E w = weightedRemainder (Q.filter Squarefree) E w := by
  classical
  unfold weightedRemainder
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hnot
  by_contra hterm
  exact hnot (mem_filter.mpr ⟨hq, hw q (mul_ne_zero_iff.mp hterm).1⟩)

/-- The true squarefree product restriction splits into independent squarefree
factors and the literal coprimality condition retained by dispersion. -/
theorem weightedRemainder_squarefree_convolution (Q : Finset ℕ) (E : ℕ → ℂ) (f g : ArithmeticFunction ℂ) :
    weightedRemainder (Q.filter Squarefree) E (f * g) =
      ∑ p ∈ productPairDomain Q, if p.1.Coprime p.2 then
        squarefreeArithmeticFactor f p.1 * squarefreeArithmeticFactor g p.2 * E (p.1 * p.2) else 0 := by
  classical
  have hdomain : productPairDomain (Q.filter Squarefree) =
      (productPairDomain Q).filter (fun p ↦ Squarefree (p.1 * p.2)) := by
    ext p
    simp only [mem_productPairDomain, mem_filter, and_assoc]
  unfold weightedRemainder
  rw [complex_convolution_weighted_sum_eq_pairs, hdomain, sum_filter]
  apply sum_congr rfl
  intro p hp
  simp only [Nat.squarefree_mul_iff, squarefreeArithmeticFactor_apply]
  by_cases hcop : p.1.Coprime p.2 <;> by_cases hr : Squarefree p.1 <;> by_cases hs : Squarefree p.2 <;>
    simp only [hcop, hr, hs, and_self, false_and, and_false, and_true, true_and, ite_self, ite_true, ite_false, zero_mul, mul_zero]

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem actualTwoStageComplexCoefficient_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualTwoStageComplexCoefficient A e N hN L R q ≠ 0) : Squarefree q := by
  have hmem := actualTwoStageComplexCoefficient_mem_carrier A e N hN L R hq
  have hlarge : Squarefree (largePrimeProduct (largeStagePrimes N)) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr hpr
      change IsRelPrime p r
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (largeStagePrimes_prime hp) (largeStagePrimes_prime hr)).mpr hpr
    · intro p hp
      exact (largeStagePrimes_prime hp).squarefree
  have hprod := (Nat.squarefree_mul (stage_products_coprime A e N hN L R)).mpr
    ⟨(smallStageSieve A e N hN L R).prodPrimes_squarefree, hlarge⟩
  exact hprod.squarefree_of_dvd (Nat.dvd_of_mem_divisors hmem)

theorem actualRhoTwoStageCoefficient_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualRhoTwoStageCoefficient A e N hN L R q ≠ 0) : Squarefree q := by
  rw [actualRhoTwoStageCoefficient, ArithmeticFunction.mul_apply] at hq
  obtain ⟨p, hp, hterm⟩ := exists_ne_zero_of_sum_ne_zero hq
  obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp hterm
  have hcop := (rho_coprime_actual_twoStage_support A e N hN L R hright hleft).symm
  have hsq := (Nat.squarefree_mul hcop).mpr ⟨actualTwoStageComplexCoefficient_squarefree A e N hN L R hleft,
    rhoExpandedCoefficient_squarefree _ _ _ _ hright⟩
  exact (Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ hsq

def squarefreeFusedSieveCarrier (N : ℝ) : Finset ℕ := (fusedSieveCarrier N).filter Squarefree

def retainedSquarefreeFamilyFunctional {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) (w : ArithmeticFunction ℂ) : ℂ :=
  weightedRemainder (squarefreeFusedSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ))
      (w * actualRhoCoefficient A N) -
    weightedRemainder (actualCarrier A e N hN L R) (fun q ↦ (LinearSieve.primeDensity q : ℂ)) w *
      weightedRemainder (rhoSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ)) (actualRhoCoefficient A N)

theorem retainedFullSignedRemainder_eq_squarefree_family_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) [NeZero (codeModulus N)] :
    retainedFullSignedRemainder A e N hN L R g =
      ∑ t : RosserFourierIndex N, rosserFamilyCoefficient (N := N) (largeRosserLevel N) t *
        retainedSquarefreeFamilyFunctional A e N hN L R g (actualFamilyWeight A e N hN L R t) := by
  classical
  change weightedRemainder (fusedSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ))
      (actualRhoTwoStageCoefficient A e N hN L R) - (actualTwoStageMain A e N hN L R : ℂ) *
      weightedRemainder (rhoSieveCarrier N) (fun q ↦ (retainedRootTest A e N hN L R g q : ℂ)) (actualRhoCoefficient A N) = _
  rw [weightedRemainder_squarefree_support _ _ _ (fun q hq ↦ actualRhoTwoStageCoefficient_squarefree A e N hN L R hq),
    actualRhoTwoStageCoefficient_family_M26 A e N hN L R, weightedRemainder_finite_family,
    actualTwoStageMain_eq_weightedRemainder, actualTwoStageComplexCoefficient_family_M26 A e N hN L R,
    weightedRemainder_finite_family, sum_mul, ← sum_sub_distrib]
  apply sum_congr (by ext t; simp)
  intro t ht
  unfold retainedSquarefreeFamilyFunctional squarefreeFusedSieveCarrier
  ring

end

end Erdos287.PairPrimeMoment
