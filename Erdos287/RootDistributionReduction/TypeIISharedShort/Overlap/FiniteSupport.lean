module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteCover

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_sum_le_of_injective_support {α β : Type*}
    (S : Finset α) (T : Finset β) (F : α → β) (hF : Function.Injective F)
    (f : α → ℝ) (g : β → ℝ)
    (hsupport : ∀ a ∈ S, f a ≠ 0 → F a ∈ T)
    (hbound : ∀ a ∈ S, f a ≤ g (F a)) (hg : ∀ b ∈ T, 0 ≤ g b) :
    (∑ a ∈ S, f a) ≤ ∑ b ∈ T, g b := by
  classical
  let S' := S.filter fun a => f a ≠ 0
  have he : (∑ a ∈ S, f a) = ∑ a ∈ S', f a := by
    symm
    apply sum_subset (filter_subset _ _)
    intro a ha hnot
    by_contra hf
    exact hnot (mem_filter.mpr ⟨ha, hf⟩)
  have hi : S'.image F ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact hsupport a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  calc
    _ = ∑ a ∈ S', f a := he
    _ ≤ ∑ a ∈ S', g (F a) := sum_le_sum fun a ha => hbound a (mem_filter.mp ha).1
    _ = ∑ b ∈ S'.image F, g b := (sum_image hF.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi (fun b hb hnot => hg b hb)

end Erdos287.PairPrimeMoment
