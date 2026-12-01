import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Ico

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem typeIFirstFibreEnergy_small_Ico_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hHF : H₀ < F) (d : ℕ) (hd : 0 < d) (A : ℤ)
    (hmodN : ∀ a b p, p ∈ S a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      (typeIFirstFibreEnergy (typeIFirstOffDiagonal (S a b) A) d A : ℝ)) ≤
        2 * N ^ (1 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / F := by
  apply typeIFirstFibreEnergy_small_Ico_le R H F S hS R₀ H₀ hR hH hFR hH₀ hHF d hd A
    (N ^ (1 / (10 : ℝ) ^ 18)) (Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _)
  intro a b p hp
  have hr := typeIFirst_Ico_row_pair_bounds R H F a b R₀ ((NeZero.pos F).trans_le hFR) hR p (hS a b hp)
  exact divisor_card_le_tiny_rpow_M26 hN (typeIFirstNativeModulus_bounds d hd p hr.1 hr.2.2.1).1
    (hmodN a b p hp)

theorem typeIFirstFibreEnergy_large_Ico_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hFH : F ≤ H₀) (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0)
    (hmodN : ∀ a b p, p ∈ S a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ))
    (hrN : ∀ r ∈ R, (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : ZMod F, ∑ b : ZMod F, (typeIFirstFibreEnergy (S a b) d A : ℝ)) ≤
      4 * N ^ (1 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * N ^ (2 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 / F := by
  have hN0 := pos_of_M26_quarter_le hN
  have hR₀ := (NeZero.pos F).trans_le hFR
  have hbase := typeIFirstFibreEnergy_large_Ico_le R H F S hS R₀ H₀ hR hH hFR hFH d hd A hA
    (N ^ (1 / (10 : ℝ) ^ 18)) (N ^ (1 / (10 : ℝ) ^ 18))
    (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hN0.le _)
    (fun a b p hp ↦ by
      have hr := typeIFirst_Ico_row_pair_bounds R H F a b R₀ hR₀ hR p (hS a b hp)
      exact divisor_card_le_tiny_rpow_M26 hN (typeIFirstNativeModulus_bounds d hd p hr.1 hr.2.2.1).1
        (hmodN a b p hp))
    (fun r hr ↦ divisor_card_le_tiny_rpow_M26 hN (hR₀.trans_le (mem_Ico.mp (hR hr)).1) (hrN r hr))
  convert hbase using 1
  have he : N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) =
      N ^ (2 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
  rw [show 4 * N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) =
    4 * (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) by ring, he]

theorem typeIFirstCoefficientEnergy_Ico_total_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ : ℕ) (hR₀ : 0 < R₀) (H₀ ξ : ℝ) (hR : R ⊆ Ico R₀ (2 * R₀))
    (d : ℕ) (hd : 0 < d) (A : ℤ)
    (hmodN : ∀ a b p, p ∈ S a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : ZMod F, ∑ b : ZMod F, typeIFirstCoefficientEnergy f d R₀ H₀ ξ (S a b) A) ≤
      (∑ a : ZMod F, ∑ b : ZMod F, (typeIFirstFibreEnergy (S a b) d A : ℝ)) *
        N ^ (4 / (10 : ℝ) ^ 18) := by
  classical
  rw [sum_mul]
  apply sum_le_sum
  intro a ha
  rw [sum_mul]
  apply sum_le_sum
  intro b hb
  apply typeIFirstCoefficientEnergy_M26 hN f hf d hd R₀ H₀ ξ (Nat.cast_nonneg _) (S a b) A
  intro p hp
  have hr := typeIFirst_Ico_row_pair_bounds R H F a b R₀ hR₀ hR p (hS a b hp)
  have hv := typeIFirstNativeModulus_bounds d hd p hr.1 hr.2.2.1
  exact ⟨⟨hr.1, by exact_mod_cast hr.2.1,
      (by exact_mod_cast hv.2.1 : ((d * p.1.1 : ℕ) : ℝ) ≤ typeIFirstNativeModulus d p).trans (hmodN a b p hp)⟩,
    ⟨hr.2.2.1, by exact_mod_cast hr.2.2.2,
      (by exact_mod_cast hv.2.2 : ((d * p.2.1 : ℕ) : ℝ) ≤ typeIFirstNativeModulus d p).trans (hmodN a b p hp)⟩⟩

theorem typeIFirstCoefficientEnergy_small_Ico_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hHF : H₀ < F)
    (d : ℕ) (hd : 0 < d) (A : ℤ) (ξ : ℝ)
    (hmodN : ∀ a b p, p ∈ S a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ (typeIFirstOffDiagonal (S a b) A) A) ≤
        2 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / F := by
  have hN0 := pos_of_M26_quarter_le hN
  have hnorm := typeIFirstCoefficientEnergy_Ico_total_M26 hN f hf R H F
    (fun a b ↦ typeIFirstOffDiagonal (S a b) A)
    (fun a b ↦ (filter_subset _ _).trans (hS a b)) R₀ ((NeZero.pos F).trans_le hFR)
    H₀ ξ hR d hd A (fun a b p hp ↦ hmodN a b p (mem_filter.mp hp).1)
  have hcount := typeIFirstFibreEnergy_small_Ico_M26 hN R H F S hS R₀ H₀ hR hH
    hFR hH₀ hHF d hd A hmodN
  apply hnorm.trans
  apply (mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hN0.le _)).trans_eq
  have he : N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) =
      N ^ (5 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
  calc
    _ = 2 * (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18)) *
        (R₀ : ℝ) ^ 2 * H₀ / F := by ring
    _ = _ := by rw [he]

theorem typeIFirstCoefficientEnergy_large_Ico_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hFH : F ≤ H₀) (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (ξ : ℝ)
    (hmodN : ∀ a b p, p ∈ S a b → (typeIFirstNativeModulus d p : ℝ) ≤ N ^ (3 : ℕ))
    (hrN : ∀ r ∈ R, (r : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ (typeIFirstOffDiagonal (S a b) A) A) ≤
      4 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * N ^ (6 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 / F := by
  have hN0 := pos_of_M26_quarter_le hN
  have hnorm := typeIFirstCoefficientEnergy_Ico_total_M26 hN f hf R H F
    (fun a b ↦ typeIFirstOffDiagonal (S a b) A)
    (fun a b ↦ (filter_subset _ _).trans (hS a b)) R₀ ((NeZero.pos F).trans_le hFR)
    H₀ ξ hR d hd A (fun a b p hp ↦ hmodN a b p (mem_filter.mp hp).1)
  have hcount := typeIFirstFibreEnergy_large_Ico_M26 hN R H F
    (fun a b ↦ typeIFirstOffDiagonal (S a b) A)
    (fun a b ↦ (filter_subset _ _).trans (hS a b)) R₀ H₀ hR hH hFR hFH d hd A hA
    (fun a b p hp ↦ hmodN a b p (mem_filter.mp hp).1) hrN
  apply hnorm.trans
  apply (mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hN0.le _)).trans_eq
  have he₅ : N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) =
      N ^ (5 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
  have he₆ : N ^ (2 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18) =
      N ^ (6 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
  calc
    _ = 4 * (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18)) *
          (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * (N ^ (2 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18)) *
          R₀ * (H₀ : ℝ) ^ 3 / F := by ring
    _ = _ := by rw [he₅, he₆]

end

end Erdos287.PairPrimeMoment
