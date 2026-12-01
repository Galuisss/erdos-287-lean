import Erdos287.PairPrimeMoment.Weight

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def pairWindowMoment {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : 1 < N) (L R : ℕ) : ℝ :=
  A.pairPrimeMoment (Finset.Ioc L R)
    (fun r ↦ if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      A.maynardWeight (sieveCoefficients N hN) r else 0) (e (.inl 0)) (e (.inl 1))

def twoStageMoment {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc L R, sourceWeight A e N (one_lt_of_M26_quarter_le hN) r *
    actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r)

theorem pair_prime_pointwise_le {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R r : ℕ)
    (hr : N ≤ r) :
    (if r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus] then
      A.maynardWeight (sieveCoefficients N (one_lt_of_M26_quarter_le hN)) r else 0) *
        (A.primeIndicator (e (.inl 0)) r * A.primeIndicator (e (.inl 1)) r) ≤
      sourceWeight A e N (one_lt_of_M26_quarter_le hN) r *
        actualUpperWeight A e N hN L R (A.primeForm (e (.inl 1)) r) := by
  by_cases hw : r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
  · simp only [sourceWeight, hw, ite_true]
    by_cases hp : (A.primeForm (e (.inl 0)) r).Prime
    · by_cases hq : (A.primeForm (e (.inl 1)) r).Prime
      · simp only [IntegerTemplate.primeIndicator, hp, hq, ite_true, mul_one]
        rw [sieveJointSmall_weight_eq_original_at_pair_primes_M26 A e hN hr hp hq]
        have hNm : N < (A.primeForm (e (.inl 1)) r : ℝ) :=
          hr.trans_lt (by exact_mod_cast primeForm_gt_variable A (e (.inl 1)) r)
        exact le_mul_of_one_le_right (A.maynardWeight_nonneg _ _) (actualUpperWeight_prime_majorant A e N hN L R hq hNm)
      · simp only [IntegerTemplate.primeIndicator, hp, hq, ite_true, ite_false, mul_zero, mul_one]
        exact mul_nonneg (A.maynardWeight_nonneg _ _) (actualUpperWeight_nonneg A e N hN L R _)
    · simp only [IntegerTemplate.primeIndicator, hp, ite_false, zero_mul, mul_zero, le_refl]
  · simp only [sourceWeight, hw, ite_false, zero_mul, le_refl]

theorem pairWindowMoment_le_twoStageMoment {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) :
    pairWindowMoment A e N (one_lt_of_M26_quarter_le hN) L R ≤ twoStageMoment A e N hN L R := by
  unfold pairWindowMoment IntegerTemplate.pairPrimeMoment twoStageMoment
  apply Finset.sum_le_sum
  intro r hr
  exact pair_prime_pointwise_le A e N hN L R r (hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le))

end

end Erdos287.PairPrimeMoment
