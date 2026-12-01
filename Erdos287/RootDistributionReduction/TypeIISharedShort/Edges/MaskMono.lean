import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteCover

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_masked_double_sum_mono {α β : Type*}
    (I : Finset α) (J : α → Finset β) (W : α → β → ℝ)
    (hW : ∀ a ∈ I, ∀ b ∈ J a, 0 ≤ W a b) (P Q : α → β → Prop)
    (hPQ : ∀ a ∈ I, ∀ b ∈ J a, P a b → Q a b) :
    (∑ a ∈ I, ∑ b ∈ J a, if P a b then W a b else 0) ≤
      ∑ a ∈ I, ∑ b ∈ J a, if Q a b then W a b else 0 := by
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  by_cases hp : P a b
  · simp only [hp, hPQ a ha b hb hp, ite_true, le_refl]
  · simp only [hp, ite_false]
    split_ifs
    · exact hW a ha b hb
    · exact le_rfl

end
end Erdos287.PairPrimeMoment
