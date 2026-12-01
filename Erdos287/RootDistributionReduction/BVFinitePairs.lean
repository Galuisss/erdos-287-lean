import Erdos287.WeightedBV

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.BombieriVinogradov

theorem divisor_pair_fiber_card (S : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ)
    (hdiv : ∀ p ∈ S, p.1 ∣ m p ∧ p.2 ∣ m p) {r : ℕ} (hr : 0 < r) :
    (S.filter (fun p ↦ m p = r)).card ≤ r.divisors.card ^ 2 := by
  classical
  have hc : (S.filter (fun p ↦ m p = r)).card ≤ (r.divisors ×ˢ r.divisors).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p)
    · intro p hp
      have hh := mem_filter.mp hp
      have hd := hdiv p hh.1
      rw [hh.2] at hd
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd.1, hr.ne'⟩, Nat.mem_divisors.mpr ⟨hd.2, hr.ne'⟩⟩
    · intro p hp t ht hpt
      exact hpt
  simpa only [card_product, pow_two] using hc

theorem divisor_pair_fiber_weight (S : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (w : ℕ × ℕ → ℝ)
    (hdiv : ∀ p ∈ S, p.1 ∣ m p ∧ p.2 ∣ m p) {C : ℝ} (hC : 0 ≤ C) (H : ℕ)
    (hw : ∀ p ∈ S, w p ≤ C * (p.1.divisors.card : ℝ) ^ H) {r : ℕ} (hr : 0 < r) :
    (∑ p ∈ S.filter (fun p ↦ m p = r), w p) ≤ C * (r.divisors.card : ℝ) ^ (H + 2) := by
  classical
  calc
    _ ≤ ∑ _p ∈ S.filter (fun p ↦ m p = r), C * (r.divisors.card : ℝ) ^ H := by
      apply sum_le_sum
      intro p hp
      have hh := mem_filter.mp hp
      have hd := (hdiv p hh.1).1
      rw [hh.2] at hd
      have hc : (p.1.divisors.card : ℝ) ≤ r.divisors.card := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hr.ne' hd)
      exact (hw p hh.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc H) hC)
    _ = ((S.filter (fun p ↦ m p = r)).card : ℝ) * (C * (r.divisors.card : ℝ) ^ H) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((r.divisors.card : ℝ) ^ 2) * (C * (r.divisors.card : ℝ) ^ H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast divisor_pair_fiber_card S m hdiv hr) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem finite_pair_discrepancy_le_weighted_mean (S : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (w : ℕ × ℕ → ℝ)
    (hdiv : ∀ p ∈ S, p.1 ∣ m p ∧ p.2 ∣ m p) {C : ℝ} (hC : 0 ≤ C) (H : ℕ)
    (hw : ∀ p ∈ S, w p ≤ C * (p.1.divisors.card : ℝ) ^ H) (X : ℝ) (Z : ℕ)
    (hmap : ∀ p ∈ S, m p ∈ Icc 1 Z) :
    (∑ p ∈ S, w p * progressionDiscrepancy X (m p)) ≤ C * WeightedBV.divisorWeightedMean (H + 2) X Z := by
  classical
  calc
    _ = ∑ r ∈ Icc 1 Z, ∑ p ∈ S.filter (fun p ↦ m p = r), w p * progressionDiscrepancy X (m p) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ r ∈ Icc 1 Z, (C * (r.divisors.card : ℝ) ^ (H + 2)) * progressionDiscrepancy X r := by
      apply sum_le_sum
      intro r hr
      have hr0 : 0 < r := (mem_Icc.mp hr).1
      letI : NeZero r := ⟨hr0.ne'⟩
      calc
        _ = (∑ p ∈ S.filter (fun p ↦ m p = r), w p) * progressionDiscrepancy X r := by
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (divisor_pair_fiber_weight S m w hdiv hC H hw hr0)
          (WeightedBV.progressionDiscrepancy_nonneg X r)
    _ = _ := by unfold WeightedBV.divisorWeightedMean; simp only [mul_sum, mul_assoc]

end

end Erdos287.PairPrimeMoment
