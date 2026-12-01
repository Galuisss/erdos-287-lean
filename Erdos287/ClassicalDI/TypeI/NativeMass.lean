import Erdos287.ClassicalDI.TypeI.SecondSource
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.NativeBox

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset Erdos287.PairPrimeMoment

attribute [local irreducible] M0 Erdos287.M26

theorem nativeFirstMass_small_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hHF : H₀ < F)
    (d : ℕ) (hd : 0 < d) (A : ℤ) (ξ : ℝ)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    (∑ α : ZMod F, ∑ β : ZMod F,
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
          typeIFirstRowCarrier R H F α β) A) A) ≤
      2 * x ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / F := by
  apply typeIFirstCoefficientEnergy_small_Ico_M26 (Threshold.legacy_quarter_le hx) f hf R H F
    (fun α β => typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β)
    (fun α β => Subset.rfl) R₀ H₀ hR hH hFR hH₀ hHF d hd A ξ
  intro α β p hp
  exact (show (typeIFirstNativeModulus d p : ℝ) ≤
    (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) by
      exact_mod_cast typeIFirstNativeModulus_le_Ico R H F α β R₀ hR d p hp).trans hscale

theorem nativeFirstMass_large_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hFH : F ≤ H₀) (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (ξ : ℝ)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    (∑ α : ZMod F, ∑ β : ZMod F,
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
          typeIFirstRowCarrier R H F α β) A) A) ≤
      4 * x ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * x ^ (6 / (10 : ℝ) ^ 18) * R₀ * (H₀ : ℝ) ^ 3 / F := by
  apply typeIFirstCoefficientEnergy_large_Ico_M26 (Threshold.legacy_quarter_le hx) f hf R H F
    (fun α β => typeIFirstRowCarrier R H F α β ×ˢ typeIFirstRowCarrier R H F α β)
    (fun α β => Subset.rfl) R₀ H₀ hR hH hFR hFH d hd A hA ξ
  · intro α β p hp
    exact (show (typeIFirstNativeModulus d p : ℝ) ≤
      (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) by
        exact_mod_cast typeIFirstNativeModulus_le_Ico R H F α β R₀ hR d p hp).trans hscale
  · intro r hr
    have hR₀ := (NeZero.pos F).trans_le hFR
    have htwo : 0 < 2 * R₀ := Nat.mul_pos (by decide) hR₀
    have hupper : 2 * R₀ ≤ d ^ 2 * (2 * R₀) * (2 * R₀) := by
      calc
        _ ≤ (2 * R₀) * (d ^ 2 * (2 * R₀)) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hd 2) htwo)
        _ = _ := by ring
    have hnat := (mem_Ico.mp (hR hr)).2.le.trans hupper
    exact (show (r : ℝ) ≤ (d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) by exact_mod_cast hnat).trans hscale

theorem nativeFirstMass_weighted_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hFH : F * H₀ ≤ R₀)
    (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0) (ξ : ℝ)
    (hscale : ((d ^ 2 * (2 * R₀) * (2 * R₀) : ℕ) : ℝ) ≤ x ^ (3 : ℕ)) :
    ((min F H.card : ℕ) : ℝ) / F *
      (∑ α : ZMod F, ∑ β : ZMod F,
        typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A) ≤
      8 * x ^ (6 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hF0 : (0 : ℝ) < F := by exact_mod_cast NeZero.pos F
  have hR0 : (0 : ℝ) < R₀ := by exact_mod_cast (NeZero.pos F).trans_le hFR
  have hH0 : (0 : ℝ) < H₀ := by exact_mod_cast hH₀
  have hcard : H.card ≤ H₀ := by
    exact (card_le_card hH).trans_eq (by simp only [Nat.card_Ico]; omega)
  have hmin : ((min F H.card : ℕ) : ℝ) ≤ min (F : ℝ) H₀ := by
    exact_mod_cast min_le_min_left F hcard
  have h56 : x ^ (5 / (10 : ℝ) ^ 18) ≤ x ^ (6 / (10 : ℝ) ^ 18) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hE0 : 0 ≤ ∑ α : ZMod F, ∑ β : ZMod F,
      typeIFirstCoefficientEnergy f d R₀ H₀ ξ
        (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
          typeIFirstRowCarrier R H F α β) A) A := by
    apply sum_nonneg
    intro α hα
    apply sum_nonneg
    intro β hβ
    unfold typeIFirstCoefficientEnergy
    positivity
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin hF0.le) hE0).trans
  by_cases hsmall : H₀ < F
  · have hsmallR : (H₀ : ℝ) ≤ F := by exact_mod_cast hsmall.le
    rw [min_eq_right hsmallR]
    have hE := nativeFirstMass_small_M0 hx f hf R H F R₀ H₀ hR hH hFR hH₀ hsmall d hd A ξ hscale
    apply (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (H₀ : ℝ) / F)).trans
    have heq : (H₀ : ℝ) / F * (2 * x ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ / F) =
        2 * x ^ (5 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 := by ring
    rw [heq]
    gcongr
    linarith only [h56, Real.rpow_nonneg hx0.le (6 / (10 : ℝ) ^ 18)]
  · have hlarge : F ≤ H₀ := by omega
    have hlargeR : (F : ℝ) ≤ H₀ := by exact_mod_cast hlarge
    rw [min_eq_left hlargeR, div_self hF0.ne', one_mul]
    have hE := nativeFirstMass_large_M0 hx f hf R H F R₀ H₀ hR hH hFR hlarge d hd A hA ξ hscale
    apply hE.trans
    have hratio : (R₀ : ℝ) * H₀ ^ 3 / F ≤ (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 := by
      apply (div_le_div_iff₀ hF0 (sq_pos_of_pos hF0)).mpr
      have hh : (F : ℝ) * H₀ ≤ R₀ := by exact_mod_cast hFH
      have hp := mul_le_mul_of_nonneg_left hh
        (show 0 ≤ (R₀ : ℝ) * H₀ ^ 2 * F by positivity)
      nlinarith only [hp]
    calc
      _ ≤ 4 * x ^ (6 / (10 : ℝ) ^ 18) * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
          4 * x ^ (6 / (10 : ℝ) ^ 18) * ((R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2) := by
        apply add_le_add
        · gcongr
        · convert mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4 * x ^ (6 / (10 : ℝ) ^ 18) by positivity) using 1 <;> ring
      _ = _ := by ring

end
end Erdos287.ClassicalDI.TypeI
