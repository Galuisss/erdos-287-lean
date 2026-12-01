import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Normalized

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIFirst_Ico_subset_Ioc (Y : ℕ) (hY : 0 < Y) :
    Ico Y (2 * Y) ⊆ Ioc (Y - 1) ((Y - 1) + Y) := by
  intro n hn
  have hh := mem_Ico.mp hn
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

theorem typeIFirst_Ico_card_le (S : Finset ℕ) (Y : ℕ) (hS : S ⊆ Ico Y (2 * Y)) :
    S.card ≤ Y := by
  exact (card_le_card hS).trans_eq (by rw [Nat.card_Ico]; omega)

theorem typeIFirst_Ico_gcd_sum_le (R : Finset ℕ) (R₀ : ℕ) (hR₀ : 0 < R₀)
    (hR : R ⊆ Ico R₀ (2 * R₀)) (D : ℝ) (hD : 0 ≤ D)
    (hdiv : ∀ r ∈ R, (r.divisors.card : ℝ) ≤ D) :
    (∑ r₁ ∈ R, ∑ r₂ ∈ R, (r₁.gcd r₂ : ℝ) / r₁) ≤ 2 * D * R₀ := by
  have hR₀R : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have hh := typeIFirst_sum_gcd_quotient_le R (2 * R₀) R₀ D hR₀R
    (fun r hr ↦ ⟨hR₀.trans_le (mem_Ico.mp (hR hr)).1,
      by exact_mod_cast (mem_Ico.mp (hR hr)).1, (mem_Ico.mp (hR hr)).2.le⟩) hdiv
  apply hh.trans
  have hc : (R.card : ℝ) ≤ R₀ := by exact_mod_cast typeIFirst_Ico_card_le R R₀ hR
  calc
    _ = 2 * D * R.card := by push_cast; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem typeIFirstFibreEnergy_small_Ico_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hH₀ : 0 < H₀) (hHF : H₀ < F)
    (d : ℕ) (hd : 0 < d) (A : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hdiv : ∀ a b p, p ∈ S a b → ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C) :
    (∑ a : ZMod F, ∑ b : ZMod F,
      (typeIFirstFibreEnergy (typeIFirstOffDiagonal (S a b) A) d A : ℝ)) ≤
        2 * C * (R₀ : ℝ) ^ 2 * H₀ / F := by
  have hR₀ := (NeZero.pos F).trans_le hFR
  have hbase := typeIFirstFibreEnergy_small_total_le R H F S hS (R₀ - 1) R₀ (H₀ - 1) H₀
    (hR.trans (typeIFirst_Ico_subset_Ioc R₀ hR₀))
    (hH.trans (typeIFirst_Ico_subset_Ioc H₀ hH₀)) hHF d hd A C hC hdiv
  apply hbase.trans
  have hcr : (R.card : ℝ) ≤ R₀ := by exact_mod_cast typeIFirst_Ico_card_le R R₀ hR
  have hch : (H.card : ℝ) ≤ H₀ := by exact_mod_cast typeIFirst_Ico_card_le H H₀ hH
  have hround := typeIFirst_quotient_round_le R₀ F (NeZero.pos F) hFR
  calc
    _ ≤ C * R₀ * (2 * (R₀ : ℝ) / F) * H₀ := by gcongr
    _ = _ := by ring

theorem typeIFirstFibreEnergy_large_Ico_le
    (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (S : ZMod F → ZMod F → Finset TypeIFirstPair)
    (hS : ∀ a b, S a b ⊆ typeIFirstRowCarrier R H F a b ×ˢ typeIFirstRowCarrier R H F a b)
    (R₀ H₀ : ℕ) (hR : R ⊆ Ico R₀ (2 * R₀)) (hH : H ⊆ Ico H₀ (2 * H₀))
    (hFR : F ≤ R₀) (hFH : F ≤ H₀) (d : ℕ) (hd : 0 < d) (A : ℤ) (hA : A ≠ 0)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdiv : ∀ a b p, p ∈ S a b → ((typeIFirstNativeModulus d p).divisors.card : ℝ) ≤ C)
    (hdivr : ∀ r ∈ R, (r.divisors.card : ℝ) ≤ D) :
    (∑ a : ZMod F, ∑ b : ZMod F, (typeIFirstFibreEnergy (S a b) d A : ℝ)) ≤
      4 * C * (R₀ : ℝ) ^ 2 * H₀ ^ 2 / (F : ℝ) ^ 2 +
        4 * C * D * R₀ * (H₀ : ℝ) ^ 3 / F := by
  have hR₀ := (NeZero.pos F).trans_le hFR
  have hH₀ := (NeZero.pos F).trans_le hFH
  have hbase := typeIFirstFibreEnergy_large_total_le R H F S hS (R₀ - 1) R₀ (H₀ - 1) H₀
    (hR.trans (typeIFirst_Ico_subset_Ioc R₀ hR₀))
    (hH.trans (typeIFirst_Ico_subset_Ioc H₀ hH₀)) d hd A hA C hC hdiv
  apply hbase.trans
  have hcr : (R.card : ℝ) ≤ R₀ := by exact_mod_cast typeIFirst_Ico_card_le R R₀ hR
  have hch : (H.card : ℝ) ≤ H₀ := by exact_mod_cast typeIFirst_Ico_card_le H H₀ hH
  have hroundr := typeIFirst_quotient_round_le R₀ F (NeZero.pos F) hFR
  have hroundh := typeIFirst_quotient_round_le H₀ F (NeZero.pos F) hFH
  have hg := typeIFirst_Ico_gcd_sum_le R R₀ hR₀ hR D hD hdivr
  calc
    _ ≤ C * ((R₀ : ℝ) * (2 * (R₀ : ℝ) / F) * H₀ * (2 * (H₀ : ℝ) / F) +
        (H₀ : ℝ) * H₀ * (2 * (H₀ : ℝ) / F) * (2 * D * R₀)) := by gcongr
    _ = _ := by ring

theorem typeIFirst_Ico_row_pair_bounds (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (a b : ZMod F) (R₀ : ℕ) (hR₀ : 0 < R₀) (hR : R ⊆ Ico R₀ (2 * R₀))
    (p : TypeIFirstPair) (hp : p ∈ typeIFirstRowCarrier R H F a b ×ˢ
      typeIFirstRowCarrier R H F a b) :
    0 < p.1.1 ∧ R₀ ≤ p.1.1 ∧ 0 < p.2.1 ∧ R₀ ≤ p.2.1 := by
  have hh := mem_product.mp hp
  have h₁ := mem_Ico.mp (hR (mem_product.mp (mem_filter.mp hh.1).1).1)
  have h₂ := mem_Ico.mp (hR (mem_product.mp (mem_filter.mp hh.2).1).1)
  omega

end

end Erdos287.PairPrimeMoment
