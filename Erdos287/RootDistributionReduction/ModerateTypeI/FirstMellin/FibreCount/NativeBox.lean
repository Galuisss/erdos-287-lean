import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.IcoNormalized

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirstNativeModulus_le_Ico (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (a b : ZMod F) (R₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (d : ℕ)
    (p : TypeIFirstPair) (hp : p ∈ typeIFirstRowCarrier R H F a b ×ˢ
      typeIFirstRowCarrier R H F a b) :
    typeIFirstNativeModulus d p ≤ d ^ 2 * (2 * R₀) * (2 * R₀) := by
  have hh := mem_product.mp hp
  have h₁ := (mem_Ico.mp (hR (mem_product.mp (mem_filter.mp hh.1).1).1)).2.le
  have h₂ := (mem_Ico.mp (hR (mem_product.mp (mem_filter.mp hh.2).1).1)).2.le
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂

theorem typeIFirstNativeB_nondiagonal_total_box_le (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (A : ℤ) (V : Finset ℕ) (W : Finset ℤ) (hW : ∀ w ∈ W, w ≠ 0) :
    (∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V, ∑ w ∈ W,
      ‖typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w‖ ^ 2) ≤
        ∑ a : ZMod F, ∑ b : ZMod F,
          typeIFirstCoefficientEnergy f d R₀ H₀ ξ
            (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F a b ×ˢ
              typeIFirstRowCarrier R H F a b) A) A := by
  classical
  exact sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦
    typeIFirstNativeB_nondiagonal_box_le f d R₀ H₀ ξ R H F a b A V W hW

attribute [local irreducible] sieveDimension M26

theorem typeIFirstNativeB_small_Ico_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hHF : H₀ < F)
    (d : ℕ) (hd : 0 < d) (A : ℤ) (ξ : ℝ)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (W : Finset ℤ) (hW : ∀ w ∈ W, w ≠ 0) :
    (∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V, ∑ w ∈ W,
      ‖typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w‖ ^ 2) ≤
        2 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / F := by
  apply (typeIFirstNativeB_nondiagonal_total_box_le f d R₀ H₀ ξ R H F A V W hW).trans
  apply typeIFirstCoefficientEnergy_small_Ico_M26 hN f hf R H F
    (fun a b ↦ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (fun a b ↦ Subset.rfl) R₀ H₀ hR hH hFR hH₀ hHF d hd A ξ
  intro a b p hp
  exact (by exact_mod_cast typeIFirstNativeModulus_le_Ico R H F a b R₀ hR d p hp :
    (typeIFirstNativeModulus d p : ℝ) ≤ (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ)).trans hscale

theorem typeIFirstNativeB_large_Ico_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hFH : F ≤ H₀) (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (ξ : ℝ)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ N ^ (3 : ℕ))
    (V : Finset ℕ) (W : Finset ℤ) (hW : ∀ w ∈ W, w ≠ 0) :
    (∑ a : ZMod F, ∑ b : ZMod F, ∑ v ∈ V, ∑ w ∈ W,
      ‖typeIFirstNativeB f d R₀ H₀ ξ R H F a b A v w‖ ^ 2) ≤
      4 * N ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * N ^ (6 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 / F := by
  apply (typeIFirstNativeB_nondiagonal_total_box_le f d R₀ H₀ ξ R H F A V W hW).trans
  apply typeIFirstCoefficientEnergy_large_Ico_M26 hN f hf R H F
    (fun a b ↦ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (fun a b ↦ Subset.rfl) R₀ H₀ hR hH hFR hFH d hd A hA ξ
  · intro a b p hp
    exact (by exact_mod_cast typeIFirstNativeModulus_le_Ico R H F a b R₀ hR d p hp :
      (typeIFirstNativeModulus d p : ℝ) ≤ (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ)).trans hscale
  · intro r hr
    have hR₀ := (NeZero.pos F).trans_le hFR
    have htwo : 0 < 2 * R₀ := Nat.mul_pos (by decide) hR₀
    have hupper : 2 * R₀ ≤ d ^ 2 * (2 * R₀) * (2 * R₀) := by
      calc
        _ ≤ (2 * R₀) * (d ^ 2 * (2 * R₀)) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hd 2) htwo)
        _ = _ := by ring
    have hnat := (mem_Ico.mp (hR hr)).2.le.trans hupper
    exact (by exact_mod_cast hnat : (r : ℝ) ≤ (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ)).trans hscale

end

end Erdos287.PairPrimeMoment
