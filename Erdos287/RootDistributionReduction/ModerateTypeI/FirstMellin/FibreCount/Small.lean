import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Residues

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstOffDiagonal (S : Finset TypeIFirstPair) (A : ℤ) : Finset TypeIFirstPair :=
  S.filter (fun p ↦ typeIFirstNativeFrequency A p ≠ 0)

theorem typeIFirstFibreEnergy_small_le (S : Finset TypeIFirstPair) (d : ℕ) (hd : 0 < d)
    (A : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hS : ∀ p ∈ S, 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.1.2 = p.2.2)
    (hdiv : ∀ p ∈ S, ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (typeIFirstFibreEnergy (typeIFirstOffDiagonal S A) d A : ℝ) ≤ C * S.card := by
  classical
  rw [typeIFirstFibreEnergy_reindex, Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ typeIFirstOffDiagonal S A, C := by
      apply sum_le_sum
      intro p hp
      have hp' := mem_filter.mp hp
      have hc := typeIFirstSubfibre_card_le_divisors_of_equal_h
        (typeIFirstOffDiagonal S A) d hd A (typeIFirstNativeModulus d p)
        (typeIFirstNativeFrequency A p) hp'.2
        (fun q hq ↦ hS q (mem_filter.mp hq).1)
      exact (by exact_mod_cast hc :
        ((typeIFirstSubfibre (typeIFirstOffDiagonal S A) d A
          (typeIFirstNativeKey d A p)).card : ℝ) ≤
            (typeIFirstNativeModulus d p).divisors.card).trans (hdiv p hp'.1)
    _ = C * (typeIFirstOffDiagonal S A).card := by simp [mul_comm]
    _ ≤ C * S.card := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact_mod_cast card_filter_le S _

theorem typeIFirstFibreEnergy_small_residue_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F)
    (S : Finset TypeIFirstPair)
    (hS : S ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (Lr Yr Lh Yh : ℕ) (hR : R ⊆ Ioc Lr (Lr + Yr)) (hH : H ⊆ Ioc Lh (Lh + Yh))
    (hYh : Yh < F) (d : ℕ) (hd : 0 < d) (A : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hdiv : ∀ p ∈ S, ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (typeIFirstFibreEnergy (typeIFirstOffDiagonal S A) d A : ℝ) ≤
      C * ((typeIFirstResidueClass R F a).card : ℝ) ^ 2 *
        (typeIFirstResidueClass H F b).card := by
  have hpoints (p : TypeIFirstPair) (hp : p ∈ S) :
      0 < p.1.1 ∧ 0 < p.2.1 ∧ p.1.2 = p.2.2 := by
    have hh := mem_product.mp (hS hp)
    have h₁ := mem_product.mp (mem_filter.mp hh.1).1
    have h₂ := mem_product.mp (mem_filter.mp hh.2).1
    exact ⟨lt_of_le_of_lt (Nat.zero_le Lr) (mem_Ioc.mp (hR h₁.1)).1,
      lt_of_le_of_lt (Nat.zero_le Lr) (mem_Ioc.mp (hR h₂.1)).1,
      typeIFirstRowCarrier_equal_h R H F a b Lh Yh hH hYh p (hS hp)⟩
  have hcard : S.card ≤ (typeIFirstResidueClass R F a).card ^ 2 *
      (typeIFirstResidueClass H F b).card := by
    have hc := card_le_card hS
    rw [typeIFirstRowCarrier_eq, card_product, card_product] at hc
    have hh := typeIFirstResidueClass_card_le_one H F b Lh Yh hH hYh
    have hh₂ : (typeIFirstResidueClass H F b).card * (typeIFirstResidueClass H F b).card ≤
        (typeIFirstResidueClass H F b).card := by
      simpa only [mul_one] using Nat.mul_le_mul_left (typeIFirstResidueClass H F b).card hh
    exact hc.trans (by
      calc
        _ = (typeIFirstResidueClass R F a).card ^ 2 *
            ((typeIFirstResidueClass H F b).card * (typeIFirstResidueClass H F b).card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hh₂)
  exact (typeIFirstFibreEnergy_small_le S d hd A C hC hpoints hdiv).trans (by
    rw [mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hC)

theorem typeIFirstFibreEnergy_small_total_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (Lr Yr Lh Yh : ℕ) (hR : R ⊆ Ioc Lr (Lr + Yr)) (hH : H ⊆ Ioc Lh (Lh + Yh))
    (hYh : Yh < F) (d : ℕ) (hd : 0 < d) (A : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hdiv : ∀ a b p, p ∈ S a b → ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      (typeIFirstFibreEnergy (typeIFirstOffDiagonal (S a b) A) d A : ℝ)) ≤
        C * R.card * (Yr / F + 1 : ℕ) * H.card := by
  classical
  calc
    _ ≤ ∑ a : ZMod F, ∑ b : ZMod F,
        C * ((typeIFirstResidueClass R F a).card : ℝ) ^ 2 *
          (typeIFirstResidueClass H F b).card := by
      exact sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦
        typeIFirstFibreEnergy_small_residue_le R H F a b (S a b) (hS a b)
          Lr Yr Lh Yh hR hH hYh d hd A C hC (hdiv a b)
    _ = C * (∑ a : ZMod F, ((typeIFirstResidueClass R F a).card : ℝ) ^ 2) * H.card := by
      simp_rw [← mul_sum]
      rw [← Nat.cast_sum, typeIFirstResidueClass_sum_card, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ hC
      exact_mod_cast typeIFirstResidueClass_sum_sq_le R F Lr Yr hR

end

end Erdos287.PairPrimeMoment
