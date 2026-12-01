import Erdos287.RootDistributionReduction.FullPoissonTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem positive_nat_finset_card_le (S : Finset ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ R) : (S.card : ℝ) ≤ R := by
  have hsub : S ⊆ Icc 1 ⌊R⌋₊ := fun n hn ↦ mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  have hc : S.card ≤ ⌊R⌋₊ := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  exact (show (S.card : ℝ) ≤ ⌊R⌋₊ by exact_mod_cast hc).trans (Nat.floor_le hR)

theorem pairLabelCarrier_card (Q T : Finset ℕ) : (pairLabelCarrier Q T).card = (Q.card * T.card) ^ 2 := by
  classical
  rw [pairLabelCarrier, card_image_of_injective _ twoColumnLabels_injective, card_product, card_product]
  ring

attribute [local irreducible] sieveDimension M26

theorem actual_retainedLabelCarrier_card_le {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) :
    ((retainedLabelCarrier (sieveMarkedCoefficients e N hN).support).card : ℝ) ≤ N ^ (2 * sieveDelta) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  apply positive_nat_finset_card_le _ (by positivity)
  intro aux haux
  refine ⟨retainedLabelCarrier_pos _ (fun d hd ↦ (sieveMarkedCoefficients_support e hN hd).1) haux, ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.mp haux
  have hh := mem_product.mp hp
  exact retained_merged_label_bound e hN hh.1 hh.2

theorem actual_pairLabelCarrier_card_le {m n : ℕ} (e : (Fin m ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : 1 < N) (T : Finset ℕ) (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) :
    ((pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N hN).support) T).card : ℝ) ≤ N ^ (7 : ℕ) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hQ := actual_retainedLabelCarrier_card_le e hN
  have hTc := positive_nat_finset_card_le T (by positivity : 0 ≤ N ^ (3 : ℕ)) hT
  rw [pairLabelCarrier_card, Nat.cast_pow, Nat.cast_mul]
  calc
    _ ≤ (N ^ (2 * sieveDelta) * N ^ (3 : ℕ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hQ hTc (by positivity) (by positivity)) 2
    _ = N ^ ((2 * sieveDelta + 3) * (2 : ℝ)) := by
      rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0, ← Real.rpow_mul_natCast hN0.le]
      norm_num
    _ ≤ N ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num [sieveDelta])
    _ = _ := Real.rpow_natCast N 7

/-- All actual λ auxiliary labels and both independent WF divisor labels are
included in this uniform finite Poisson truncation error. -/
theorem actual_smoothedCRT_tail_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) (short v₁ v₂ : ℕ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ‖smoothedCRTColumnPair A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f T short v₁ v₂ M -
      actualSmoothedCRTTruncation A e N hN f T short v₁ v₂ M‖ ≤ N ^ (-82 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (actual_smoothedCRT_all_labels_tail_M26 A e hN hM hMN f hf T hT short v₁ v₂ hv₁ hv₂).trans
  calc
    _ ≤ N ^ (7 : ℕ) * N ^ (-89 : ℝ) := mul_le_mul_of_nonneg_right
      (actual_pairLabelCarrier_card_le e (one_lt_of_M26_quarter_le hN) T hT) (by positivity)
    _ = _ := by rw [← Real.rpow_natCast N 7, ← Real.rpow_add hN0]; norm_num

end

end Erdos287.PairPrimeMoment
