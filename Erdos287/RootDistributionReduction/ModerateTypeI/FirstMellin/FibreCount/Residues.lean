import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Native

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIFirstResidueClass (S : Finset ℕ) (F : ℕ) [NeZero F] (a : ZMod F) : Finset ℕ :=
  S.filter (fun n ↦ (n : ZMod F) = a)

theorem typeIFirstRowCarrier_eq (R H : Finset ℕ) (F : ℕ) [NeZero F] (a b : ZMod F) :
    typeIFirstRowCarrier R H F a b =
      typeIFirstResidueClass R F a ×ˢ typeIFirstResidueClass H F b := by
  ext p
  simp [typeIFirstRowCarrier, typeIFirstResidueClass, and_left_comm, and_assoc]

theorem typeIFirstResidueClass_card_le (S : Finset ℕ) (F : ℕ) [NeZero F]
    (a : ZMod F) (L Y : ℕ) (hS : S ⊆ Ioc L (L + Y)) :
    (typeIFirstResidueClass S F a).card ≤ Y / F + 1 := by
  classical
  have hsub : typeIFirstResidueClass S F a ⊆
      (Ioc L (L + Y)).filter (fun n ↦ (n : ZMod F) = a) := by
    intro n hn
    have hh := mem_filter.mp hn
    exact mem_filter.mpr ⟨hS hh.1, hh.2⟩
  exact (card_le_card hsub).trans (by
    simpa only [one_dvd, and_true, Nat.lcm_one_right] using
      ProgressionDivisors.progression_divisor_card L Y F 1 a)

theorem typeIFirstResidueClass_card_le_one (S : Finset ℕ) (F : ℕ) [NeZero F]
    (a : ZMod F) (L Y : ℕ) (hS : S ⊆ Ioc L (L + Y)) (hY : Y < F) :
    (typeIFirstResidueClass S F a).card ≤ 1 := by
  simpa only [Nat.div_eq_of_lt hY, zero_add] using
    typeIFirstResidueClass_card_le S F a L Y hS

theorem typeIFirstResidueClass_sum_card (S : Finset ℕ) (F : ℕ) [NeZero F] :
    ∑ a : ZMod F, (typeIFirstResidueClass S F a).card = S.card := by
  classical
  simpa only [typeIFirstResidueClass] using
    (card_eq_sum_card_fiberwise (s := S) (t := univ)
      (f := fun n : ℕ ↦ (n : ZMod F)) (fun n hn ↦ mem_univ _)).symm

theorem typeIFirstResidueClass_sum_sq_le (S : Finset ℕ) (F : ℕ) [NeZero F]
    (L Y : ℕ) (hS : S ⊆ Ioc L (L + Y)) :
    ∑ a : ZMod F, (typeIFirstResidueClass S F a).card ^ 2 ≤ S.card * (Y / F + 1) := by
  calc
    _ ≤ ∑ a : ZMod F, (typeIFirstResidueClass S F a).card * (Y / F + 1) := by
      apply sum_le_sum
      intro a ha
      simpa only [pow_two] using Nat.mul_le_mul_left
        (typeIFirstResidueClass S F a).card (typeIFirstResidueClass_card_le S F a L Y hS)
    _ = _ := by rw [← sum_mul, typeIFirstResidueClass_sum_card]

theorem typeIFirstRowCarrier_equal_h (R H : Finset ℕ) (F : ℕ) [NeZero F]
    (a b : ZMod F) (L Y : ℕ) (hH : H ⊆ Ioc L (L + Y)) (hY : Y < F)
    (p : TypeIFirstPair) (hp : p ∈ typeIFirstRowCarrier R H F a b ×ˢ
      typeIFirstRowCarrier R H F a b) : p.1.2 = p.2.2 := by
  have h₁ := mem_filter.mp (mem_product.mp hp).1
  have h₂ := mem_filter.mp (mem_product.mp hp).2
  apply card_le_one.mp (typeIFirstResidueClass_card_le_one H F b L Y hH hY)
  · exact mem_filter.mpr ⟨(mem_product.mp h₁.1).2, h₁.2.2⟩
  · exact mem_filter.mpr ⟨(mem_product.mp h₂.1).2, h₂.2.2⟩

end

end Erdos287.PairPrimeMoment
