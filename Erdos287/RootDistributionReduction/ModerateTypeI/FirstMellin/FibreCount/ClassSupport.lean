import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.NativeBox

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstRowClassSupport (R H : Finset ℕ) (F : ℕ) : Finset (ZMod F × ZMod F) :=
  (R.image (fun r : ℕ ↦ (r : ZMod F))) ×ˢ (H.image (fun h : ℕ ↦ (h : ZMod F)))

theorem mem_typeIFirstRowClassSupport (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) :
    (a, b) ∈ typeIFirstRowClassSupport R H F ↔ (typeIFirstRowCarrier R H F a b).Nonempty := by
  classical
  constructor
  · intro hin
    have hclasses := mem_product.mp hin
    obtain ⟨r, hr, hra⟩ := mem_image.mp hclasses.1
    obtain ⟨hval, hhv, hhb⟩ := mem_image.mp hclasses.2
    exact ⟨(r, hval), mem_filter.mpr ⟨mem_product.mpr ⟨hr, hhv⟩, hra, hhb⟩⟩
  · rintro ⟨⟨r, h⟩, hp⟩
    have hh := mem_filter.mp hp
    have hi := mem_product.mp hh.1
    exact mem_product.mpr ⟨mem_image.mpr ⟨r, hi.1, hh.2.1⟩,
      mem_image.mpr ⟨h, hi.2, hh.2.2⟩⟩

theorem typeIFirst_residue_image_card_le (S : Finset ℕ) (F : ℕ) [NeZero F] :
    (S.image (fun n : ℕ ↦ (n : ZMod F))).card ≤ min F S.card := by
  classical
  apply le_min
  · simpa only [card_univ, ZMod.card] using
      card_le_card (subset_univ (S.image (fun n : ℕ ↦ (n : ZMod F))))
  · exact card_image_le

/-- Only the nonempty original residue columns enter the first finite Cauchy factor. -/
theorem typeIFirstRowClassSupport_card_le (R H : Finset ℕ) (F : ℕ) [NeZero F] :
    (typeIFirstRowClassSupport R H F).card ≤ F * min F H.card := by
  rw [typeIFirstRowClassSupport, card_product]
  exact Nat.mul_le_mul ((typeIFirst_residue_image_card_le R F).trans (min_le_left _ _))
    (typeIFirst_residue_image_card_le H F)

theorem typeIFirst_residue_image_card_Ico (H : Finset ℕ) (F H₀ : ℕ) [NeZero F]
    (hH : H ⊆ Ico H₀ (2 * H₀)) (hH₀ : 0 < H₀) (hHF : H₀ < F) :
    (H.image (fun h : ℕ ↦ (h : ZMod F))).card = H.card := by
  classical
  apply card_image_iff.mpr
  intro h hh k hk he
  apply card_le_one.mp (typeIFirstResidueClass_card_le_one H F (h : ZMod F)
    (H₀ - 1) H₀ (hH.trans (typeIFirst_Ico_subset_Ioc H₀ hH₀)) hHF)
  · exact mem_filter.mpr ⟨hh, rfl⟩
  · exact mem_filter.mpr ⟨hk, he.symm⟩

theorem typeIFirstRowClassSupport_small_Ico_le (R H : Finset ℕ) (F H₀ : ℕ) [NeZero F]
    (hH : H ⊆ Ico H₀ (2 * H₀)) :
    (typeIFirstRowClassSupport R H F).card ≤ F * H₀ := by
  exact (typeIFirstRowClassSupport_card_le R H F).trans
    (Nat.mul_le_mul_left F ((min_le_right _ _).trans (typeIFirst_Ico_card_le H H₀ hH)))

end

end Erdos287.PairPrimeMoment
