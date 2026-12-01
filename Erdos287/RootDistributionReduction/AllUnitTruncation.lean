import Erdos287.RootDistributionReduction.ActualUnitTruncation
import Erdos287.RootDistributionReduction.AllUnitBZero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients TypeIIDeletions

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualUnitPairTail_zero_left {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hz : f r₁ = 0) : actualUnitRootPairCutoff A e N hN f short aux₁ r₁ aux₂ r₂ M V β -
      (actualUnitRootPairDensity A e N hN f short aux₁ r₁ aux₂ r₂ M V β +
        actualUnitRootPairFrequencySum A e N hN f short aux₁ r₁ aux₂ r₂ M V β) = 0 := by
  classical
  unfold actualUnitRootPairCutoff actualUnitRootPairDensity actualUnitRootPairFrequencySum
  split_ifs
  · simp only [unitRootPairCutoff, unitRootDensity, unitRootFrequencySum, retainedRootWFWeight,
      squarefreeArithmeticFactor_apply, hz, ite_self, mul_zero, zero_mul, sum_const_zero, zero_add, sub_self]
  · simp

theorem actualUnitPairTail_zero_right {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ)
    (hz : f r₂ = 0) : actualUnitRootPairCutoff A e N hN f short aux₁ r₁ aux₂ r₂ M V β -
      (actualUnitRootPairDensity A e N hN f short aux₁ r₁ aux₂ r₂ M V β +
        actualUnitRootPairFrequencySum A e N hN f short aux₁ r₁ aux₂ r₂ M V β) = 0 := by
  classical
  unfold actualUnitRootPairCutoff actualUnitRootPairDensity actualUnitRootPairFrequencySum
  split_ifs
  · simp only [unitRootPairCutoff, unitRootDensity, unitRootFrequencySum, retainedRootWFWeight,
      squarefreeArithmeticFactor_apply, hz, ite_self, mul_zero, star_zero, zero_mul, sum_const_zero, zero_add, sub_self]
  · simp

def actualSmoothUnitDensity {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualUnitRootPairDensity A e N hN f short
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M V β

/-- The original centered smooth square is its true h=0 density plus the
complete finite signed Kloosterman functional, with all lambda/WF labels paid. -/
theorem actualSmoothUnitCutoff_truncated_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (Q : Finset ℕ) (hQ : Q ⊆ fusedSieveCarrier N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T : Finset ℕ) (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (27 / 50 : ℝ))
    (short : ℕ) (V : Finset ℕ) (β : ℕ → ℂ) :
    ‖actualSmoothUnitCutoff A e N hN (rootShortFactor Q f short) T V β short M -
      (actualSmoothUnitDensity A e N hN (rootShortFactor Q f short) T V β short M +
        actualSmoothUnitFrequencySum A e N hN (rootShortFactor Q f short) T V β short M)‖ ≤
      N ^ (-80 : ℝ) * (∑ v ∈ V, ‖β v‖) ^ 2 := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hfnorm (r : ℕ) : ‖rootShortFactor Q f short r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6) :=
    (rootShortFactor_norm Q f short r).trans (hf r)
  have hTcube (r : ℕ) (hr : r ∈ T) : (r : ℝ) ≤ N ^ 3 := (hT r hr).2.trans (by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (27 / 50 : ℝ) ≤ (3 : ℕ)))
  have hmain (r : ℕ) (hr : rootShortFactor Q f short r ≠ 0) :
      ((r * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ) :=
    (fusedSieveCarrier_bounds hN1 (hQ (rootShortFactor_support Q f short r hr).2.1)).2
  have hcard : ((pairLabelCarrier
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T).card : ℝ) ≤
      N ^ (109 / 100 : ℝ) := by
    rw [pairLabelCarrier_card, Nat.cast_pow, Nat.cast_mul]
    apply (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support).card * T.card)
      (mul_le_mul (actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN))
        (positive_nat_finset_card_le T (by positivity) hT) (Nat.cast_nonneg _) (by positivity)) 2).trans
    rw [← Real.rpow_add hN0, ← Real.rpow_mul_natCast hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta])
  rw [actualSmoothUnitCutoff, actualSmoothUnitDensity, actualSmoothUnitFrequencySum,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ pairLabelCarrier
        (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
          N ^ (-82 : ℝ) * (∑ v ∈ V, ‖β v‖) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hm := (mem_pairLabelCarrier _ _ d).mp hd
      by_cases hz₁ : rootShortFactor Q f short (d (false, true)) = 0
      · rw [actualUnitPairTail_zero_left _ _ _ _ _ _ _ _ _ _ _ _ _ hz₁, norm_zero]
        positivity
      by_cases hz₂ : rootShortFactor Q f short (d (true, true)) = 0
      · rw [actualUnitPairTail_zero_right _ _ _ _ _ _ _ _ _ _ _ _ _ hz₂, norm_zero]
        positivity
      exact actualUnitRootPairCutoff_truncated_M26 A e hD hN hM hMN (rootShortFactor Q f short) hfnorm
        short _ _ _ _ V β (hT _ hm.2.1).1 (hT _ hm.2.2.2).1
        (hTcube _ hm.2.1) (hTcube _ hm.2.2.2) (hmain _ hz₁) (hmain _ hz₂)
    _ ≤ N ^ (109 / 100 : ℝ) * (N ^ (-82 : ℝ) * (∑ v ∈ V, ‖β v‖) ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = N ^ (109 / 100 - 82 : ℝ) * (∑ v ∈ V, ‖β v‖) ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hN0]
      congr 2
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (sq_nonneg _)

end

end Erdos287.PairPrimeMoment
