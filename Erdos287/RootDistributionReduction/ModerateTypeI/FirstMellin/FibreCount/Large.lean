import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Energy
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Residues
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Gcd

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirstRectangle_sum (R H : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ (R ×ˢ H) ×ˢ (R ×ˢ H), f p.1.1 p.2.1) =
      (H.card : ℝ) ^ 2 * ∑ r₁ ∈ R, ∑ r₂ ∈ R, f r₁ r₂ := by
  simp only [sum_product, sum_const, nsmul_eq_mul]
  simp_rw [← mul_sum]
  ring

theorem typeIFirstResidueClass_sum_pairs_le (R : Finset ℕ) (F : ℕ) [NeZero F]
    (f : ℕ → ℕ → ℝ) (hf : ∀ r s, 0 ≤ f r s) :
    (∑ a : ZMod F, ∑ r₁ ∈ typeIFirstResidueClass R F a,
      ∑ r₂ ∈ typeIFirstResidueClass R F a, f r₁ r₂) ≤
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, f r₁ r₂ := by
  classical
  calc
    _ ≤ ∑ a : ZMod F, ∑ r₁ ∈ typeIFirstResidueClass R F a, ∑ r₂ ∈ R, f r₁ r₂ := by
      exact sum_le_sum fun a ha ↦ sum_le_sum fun r hr ↦
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s hs hns ↦ hf r s)
    _ = _ := by
      exact sum_fiberwise_of_maps_to (g := fun r : ℕ ↦ (r : ZMod F))
        (fun r hr ↦ mem_univ _) _

theorem typeIFirstRowCarrier_total_weighted_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (Lr Yr Lh Yh : ℕ)
    (hR : R ⊆ Ioc Lr (Lr + Yr)) (hH : H ⊆ Ioc Lh (Lh + Yh)) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      ∑ p ∈ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b,
        (1 + (Yh : ℝ) * p.1.1.gcd p.2.1 / p.1.1)) ≤
      (R.card : ℝ) * (Yr / F + 1 : ℕ) * H.card * (Yh / F + 1 : ℕ) +
        (Yh : ℝ) * H.card * (Yh / F + 1 : ℕ) *
          ∑ r₁ ∈ R, ∑ r₂ ∈ R, (r₁.gcd r₂ : ℝ) / r₁ := by
  classical
  let U : ZMod F → ℝ := fun a ↦ ((typeIFirstResidueClass R F a).card : ℝ) ^ 2
  let V : ZMod F → ℝ := fun b ↦ ((typeIFirstResidueClass H F b).card : ℝ) ^ 2
  let G : ZMod F → ℝ := fun a ↦ ∑ r₁ ∈ typeIFirstResidueClass R F a,
    ∑ r₂ ∈ typeIFirstResidueClass R F a, (r₁.gcd r₂ : ℝ) / r₁
  have hU : ∑ a, U a ≤ (R.card : ℝ) * (Yr / F + 1 : ℕ) := by
    dsimp only [U]
    exact_mod_cast typeIFirstResidueClass_sum_sq_le R F Lr Yr hR
  have hV : ∑ b, V b ≤ (H.card : ℝ) * (Yh / F + 1 : ℕ) := by
    dsimp only [V]
    exact_mod_cast typeIFirstResidueClass_sum_sq_le H F Lh Yh hH
  have hG : ∑ a, G a ≤ ∑ r₁ ∈ R, ∑ r₂ ∈ R, (r₁.gcd r₂ : ℝ) / r₁ :=
    typeIFirstResidueClass_sum_pairs_le R F _ (fun _ _ ↦ by positivity)
  have heq : (∑ a : ZMod F, ∑ b : ZMod F,
      ∑ p ∈ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b,
        (1 + (Yh : ℝ) * p.1.1.gcd p.2.1 / p.1.1)) =
      (∑ a, U a) * (∑ b, V b) + (Yh : ℝ) * (∑ b, V b) * ∑ a, G a := by
    calc
      _ = ∑ a : ZMod F, ∑ b : ZMod F, V b * (U a + (Yh : ℝ) * G a) := by
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro b hb
        rw [typeIFirstRowCarrier_eq]
        have hr := typeIFirstRectangle_sum (typeIFirstResidueClass R F a)
          (typeIFirstResidueClass H F b)
          (fun r₁ r₂ ↦ 1 + (Yh : ℝ) * r₁.gcd r₂ / r₁)
        rw [hr]
        dsimp only [U, V, G]
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        simp_rw [mul_div_assoc, ← mul_sum]
        ring
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        simp_rw [← sum_mul, ← mul_sum]
        ring
  rw [heq]
  apply add_le_add
  · exact (mul_le_mul hU hV (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring)
  · have hV0 : 0 ≤ ∑ b, V b := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hG0 : 0 ≤ ∑ a, G a := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)) hG hG0 (by positivity)).trans_eq (by ring)

theorem typeIFirstFibreEnergy_large_total_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (Lr Yr Lh Yh : ℕ) (hR : R ⊆ Ioc Lr (Lr + Yr)) (hH : H ⊆ Ioc Lh (Lh + Yh))
    (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (hdiv : ∀ a b p, p ∈ S a b → ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (∑ a : ZMod F, ∑ b : ZMod F, (typeIFirstFibreEnergy (S a b) d A : ℝ)) ≤
      C * ((R.card : ℝ) * (Yr / F + 1 : ℕ) * H.card * (Yh / F + 1 : ℕ) +
        (Yh : ℝ) * H.card * (Yh / F + 1 : ℕ) *
          ∑ r₁ ∈ R, ∑ r₂ ∈ R, (r₁.gcd r₂ : ℝ) / r₁) := by
  classical
  calc
    _ ≤ ∑ a : ZMod F, ∑ b : ZMod F, C *
        ∑ p ∈ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b,
          (1 + (Yh : ℝ) * p.1.1.gcd p.2.1 / p.1.1) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply (typeIFirstFibreEnergy_weighted_le (S a b) H Lh Yh hH d hd A hA C hC
        (fun p hp ↦ by
          have hh := mem_product.mp (hS a b hp)
          have h₁ := mem_product.mp (mem_filter.mp hh.1).1
          have h₂ := mem_product.mp (mem_filter.mp hh.2).1
          exact ⟨lt_of_le_of_lt (Nat.zero_le Lr) (mem_Ioc.mp (hR h₁.1)).1,
            lt_of_le_of_lt (Nat.zero_le Lr) (mem_Ioc.mp (hR h₂.1)).1, h₁.2, h₂.2⟩)
        (hdiv a b)).trans
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (hS a b)
        (fun _ _ _ ↦ by positivity)) hC
    _ ≤ _ := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (typeIFirstRowCarrier_total_weighted_le R H F Lr Yr Lh Yh hR hH) hC

end

end Erdos287.PairPrimeMoment
