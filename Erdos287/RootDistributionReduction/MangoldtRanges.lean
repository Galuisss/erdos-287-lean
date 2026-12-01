import Erdos287.RootDistributionReduction.MangoldtAbel

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem sum_three_real_ranges {K : Type*} [AddCommMonoid K] (Q : Finset ℕ) (f : ℕ → K)
    (lo hi : ℝ) (hcut : lo ≤ hi) :
    ∑ q ∈ Q, f q = (∑ q ∈ Q.filter (fun q : ℕ ↦ (q : ℝ) ≤ lo), f q) +
      (∑ q ∈ Q.filter (fun q : ℕ ↦ lo < (q : ℝ) ∧ (q : ℝ) ≤ hi), f q) +
      ∑ q ∈ Q.filter (fun q : ℕ ↦ hi < (q : ℝ)), f q := by
  classical
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hlow : (q : ℝ) ≤ lo
  · have hmid : ¬(lo < (q : ℝ) ∧ (q : ℝ) ≤ hi) := by
      rintro ⟨hm, _⟩
      exact (not_lt_of_ge hlow) hm
    have hhi : ¬hi < (q : ℝ) := not_lt_of_ge (hlow.trans hcut)
    simp only [hlow, hmid, hhi, ite_true, ite_false, add_zero]
  · by_cases hhi : hi < (q : ℝ)
    · have hmid : ¬(lo < (q : ℝ) ∧ (q : ℝ) ≤ hi) := by
        rintro ⟨_, hm⟩
        exact (not_le_of_gt hhi) hm
      simp only [hlow, hmid, hhi, ite_true, ite_false, zero_add]
    · have hmid : lo < (q : ℝ) ∧ (q : ℝ) ≤ hi := ⟨lt_of_not_ge hlow, le_of_not_gt hhi⟩
      simp only [hlow, hmid, hhi, true_and, ite_true, ite_false, zero_add, add_zero]

attribute [local irreducible] sieveDimension M26

def mangoldtRangeRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q, actualCoefficient A e N hN L R q *
    (rootTestMass A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q -
      LinearSieve.primeDensity q * singleTestMass A e N hN L R
        (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)))

theorem mangoldtDistributionRemainder_three_ranges {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    mangoldtDistributionRemainder A e N hN L R =
      mangoldtRangeRemainder A e N hN L R (bvCarrier A e N hN L R) +
      mangoldtRangeRemainder A e N hN L R ((actualCarrier A e N hN L R).filter
        (fun q : ℕ ↦ bvSiftingLevel N < (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt N)) +
      mangoldtRangeRemainder A e N hN L R ((actualCarrier A e N hN L R).filter
        (fun q : ℕ ↦ Real.sqrt N < (q : ℝ))) := by
  have hcut : bvSiftingLevel N ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
      (by norm_num [bvSiftingLevel, WeightedBV.bvMargin])
  unfold mangoldtDistributionRemainder distributionTest mangoldtRangeRemainder bvCarrier
  exact sum_three_real_ranges (K := ℝ) _ _ _ _ hcut

theorem mangoldtRangeRemainder_eq_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) :
    (mangoldtRangeRemainder A e N hN L R Q : ℂ) =
      ∑ q ∈ Q, (actualCoefficient A e N hN L R q : ℂ) *
        (rootHBExpansion A e N hN L R q - (LinearSieve.primeDensity q : ℂ) * rootHBExpansion A e N hN L R 1) := by
  unfold mangoldtRangeRemainder
  rw [← rootTestMass_one A e N hN L R, complex_finset_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    rootTestMass_mangoldt_HB_dyadic, rootTestMass_mangoldt_HB_dyadic]
  rfl

theorem mangoldtRangeRemainder_eq_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) (Q : Finset ℕ) :
    (mangoldtRangeRemainder A e N hN L R Q : ℂ) =
      ∑ q ∈ Q, (actualCoefficient A e N hN L R q : ℂ) *
        (rootAbelExpansion A e N hN L R q - (LinearSieve.primeDensity q : ℂ) * rootAbelExpansion A e N hN L R 1) :=
  mangoldtRange_Abel A e N hN L R hLR Q

end

end Erdos287.PairPrimeMoment
