import Erdos287.RootDistributionReduction.ModerateTypeI.ActualPoisson

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem actualUnitLabelSingleTail_zero {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (short aux r : ℕ) (M : ℝ) (V : Finset ℕ) (β : ℕ → ℂ) (hz : f r = 0) :
    (∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
      actualUnitLabelShortRow A e N hN f short aux r V β u) -
      actualUnitLabelSingleTruncation A e N hN f short aux r M V β = 0 := by
  classical
  unfold actualUnitLabelShortRow actualUnitLabelSingleTruncation
  by_cases h : actualPoissonLabelGood A e N short aux r
  · simp only [dite_eq_left h, unitRootShortRow, unitRootSingleTruncation,
      retainedRootWFWeight, squarefreeArithmeticFactor_apply, hz, ite_self, mul_zero,
      zero_mul, sum_const_zero, sub_self]
  · simp only [dite_eq_right h, mul_zero, sum_const_zero, sub_self]

def actualUnitSingleTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ) (M : ℝ) : ℂ :=
  ∑ r ∈ T, ∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
    actualUnitLabelSingleTruncation A e N hN f short aux r M V β

theorem actualUnitShortRow_firstPoisson_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ))
    (hmain : ∀ r, f r ≠ 0 → ((r * short : ℕ) : ℝ) ≤ N ^ (27 / 50 : ℝ)) :
    ‖(∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
      actualUnitShortRow A e N hN f T V β short u) -
      actualUnitSingleTruncation A e N hN f T V β short M‖ ≤
        N ^ (-81 : ℝ) * ∑ v ∈ V, ‖β v‖ := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  let Q := retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support
  let F := fun r aux ↦ (∑ u ∈ Icc 0 ⌈5 * M⌉₊,
      DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
        actualUnitLabelShortRow A e N hN f short aux r V β u) -
      actualUnitLabelSingleTruncation A e N hN f short aux r M V β
  have hpoint (r : ℕ) (hr : r ∈ T) (aux : ℕ) (_haux : aux ∈ Q) :
      ‖F r aux‖ ≤ N ^ (-85 : ℝ) * ∑ v ∈ V, ‖β v‖ := by
    by_cases hz : f r = 0
    · dsimp only [F]
      rw [actualUnitLabelSingleTail_zero _ _ _ _ _ _ _ _ _ _ _ hz, norm_zero]
      positivity
    · exact actualUnitLabelSingleTruncation_tail_M26 A e hD hN hM hMN f hf short aux r V β
        (hT r hr).1 (hT r hr).2 (hmain r hz)
  have he : (∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
      actualUnitShortRow A e N hN f T V β short u) -
      actualUnitSingleTruncation A e N hN f T V β short M = ∑ r ∈ T, ∑ aux ∈ Q, F r aux := by
    unfold actualUnitShortRow actualUnitSingleTruncation F
    simp only [mul_sum, sum_sub_distrib]
    congr 1
    exact (sum_rotate_three T Q (Icc 0 ⌈5 * M⌉₊) _).symm
  have hcardT : (T.card : ℝ) ≤ N ^ (3 : ℕ) := positive_nat_finset_card_le T (by positivity) hT
  have hcardQ : (Q.card : ℝ) ≤ N ^ (2 * sieveDelta) :=
    actual_retainedLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN)
  rw [he]
  apply (finite_double_uniform_norm T Q F (by positivity) hpoint).trans
  calc
    _ ≤ N ^ (3 : ℕ) * N ^ (2 * sieveDelta) * (N ^ (-85 : ℝ) * ∑ v ∈ V, ‖β v‖) := by gcongr
    _ = N ^ (-82 + 2 * sieveDelta) * ∑ v ∈ V, ‖β v‖ := by
      rw [← Real.rpow_natCast N 3]
      calc
        _ = (N ^ (3 : ℝ) * N ^ (2 * sieveDelta) * N ^ (-85 : ℝ)) * ∑ v ∈ V, ‖β v‖ := by ring
        _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [sieveDelta]))
      (sum_nonneg (fun _ _ ↦ norm_nonneg _))

/-- The full original large-Gamma cutoff discharges the first-Poisson support bound. -/
theorem actualGammaUnitShortRow_firstPoisson_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (T V : Finset ℕ) (β : ℕ → ℂ) (short : ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖(∑ u ∈ Icc 0 ⌈5 * M⌉₊, DICutoff.schwartzPhi DICutoff.order ((u : ℝ) / M) *
      actualUnitShortRow A e N hN (rootShortFactor (gammaTypeICarrier N) f short) T V β short u) -
      actualUnitSingleTruncation A e N hN (rootShortFactor (gammaTypeICarrier N) f short) T V β short M‖ ≤
        N ^ (-81 : ℝ) * ∑ v ∈ V, ‖β v‖ := by
  apply actualUnitShortRow_firstPoisson_tail_M26 A e hD hN hM hMN _
    (fun r ↦ (rootShortFactor_norm _ _ _ r).trans (hf r)) T V β short hT
  intro r hr
  exact (gammaTypeICarrier_bounds (pos_of_M26_quarter_le hN)
    (rootShortFactor_support _ _ _ r hr).2.1).2.2.1

end

end Erdos287.PairPrimeMoment
