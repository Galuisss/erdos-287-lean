import Erdos287.RootDistributionReduction.CRTModulus

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment

attribute [local irreducible] sieveDimension M26

def bvCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : Finset ℕ :=
  (actualCarrier A e N hN L R).filter (fun q : ℕ ↦ (q : ℝ) ≤ bvSiftingLevel N)

def bvDistributionRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ q ∈ bvCarrier A e N hN L R, actualCoefficient A e N hN L R q *
    rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q

def bvTransitionRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ q ∈ (actualCarrier A e N hN L R).filter (fun q : ℕ ↦ bvSiftingLevel N < (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt N),
    actualCoefficient A e N hN L R q * rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q

/-- The super-square-root part retains the same actual coefficient and root-class discrepancy. -/
def superSqrtDistributionRemainder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ q ∈ (actualCarrier A e N hN L R).filter (fun q : ℕ ↦ Real.sqrt N < (q : ℝ)),
    actualCoefficient A e N hN L R q * rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q

theorem distributionRemainder_three_ranges {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    distributionRemainder A e N hN L R = bvDistributionRemainder A e N hN L R +
      bvTransitionRemainder A e N hN L R + superSqrtDistributionRemainder A e N hN L R := by
  classical
  have hcut : bvSiftingLevel N ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
      (by norm_num [bvSiftingLevel, WeightedBV.bvMargin])
  unfold distributionRemainder bvDistributionRemainder bvTransitionRemainder superSqrtDistributionRemainder bvCarrier
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hlow : (q : ℝ) ≤ bvSiftingLevel N
  · have hmid : ¬(bvSiftingLevel N < (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt N) := by
      rintro ⟨hm, _⟩
      exact (not_lt_of_ge hlow) hm
    have hhi : ¬Real.sqrt N < (q : ℝ) := not_lt_of_ge (hlow.trans hcut)
    simp only [hlow, hmid, hhi, ite_true, ite_false, add_zero]
  · by_cases hhi : Real.sqrt N < (q : ℝ)
    · have hmid : ¬(bvSiftingLevel N < (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt N) := by
        rintro ⟨_, hm⟩
        exact (not_le_of_gt hhi) hm
      simp only [hlow, hmid, hhi, ite_true, ite_false, zero_add]
    · have hmid : bvSiftingLevel N < (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt N := ⟨lt_of_not_ge hlow, le_of_not_gt hhi⟩
      simp only [hlow, hmid, hhi, ite_true, ite_false, true_and, zero_add, add_zero]

end

end Erdos287.PairPrimeMoment
