module

public import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteSupport

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_sum_labels_le_of_injective_support {α β : Type*}
    (S T : Finset α) (D : Finset β) (E : α → Finset β)
    (F : α → α) (hF : Function.Injective F)
    (f g : α → β → ℝ)
    (hsupport : ∀ a ∈ S, ∀ d ∈ D, f a d ≠ 0 → F a ∈ T ∧ d ∈ E (F a))
    (hbound : ∀ a ∈ S, ∀ d ∈ D, f a d ≤ g (F a) d)
    (hg : ∀ a ∈ T, ∀ d ∈ E a, 0 ≤ g a d) :
    (∑ a ∈ S, ∑ d ∈ D, f a d) ≤ ∑ a ∈ T, ∑ d ∈ E a, g a d := by
  classical
  let G : α × β → (Σ _a : α, β) := fun p => ⟨F p.1, p.2⟩
  have hG : Function.Injective G := by
    intro p q hpq
    apply Prod.ext
    · exact hF (congrArg (fun z : Σ _a : α, β => z.1) hpq)
    · exact congrArg (fun z : Σ _a : α, β => z.2) hpq
  have hh := typeIIShared_sum_le_of_injective_support (S ×ˢ D) (T.sigma E) G hG
    (fun p => f p.1 p.2) (fun p => g p.1 p.2)
    (fun p hp hpne => mem_sigma.mpr
      (hsupport p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hpne))
    (fun p hp => hbound p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun p hp => hg p.1 (mem_sigma.mp hp).1 p.2 (mem_sigma.mp hp).2)
  simpa only [sum_product, sum_sigma] using hh

end Erdos287.PairPrimeMoment
