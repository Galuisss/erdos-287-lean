module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_sum_three_reverse {α β γ δ : Type*} [AddCommMonoid δ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (f : α → β → γ → δ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c) = ∑ c ∈ C, ∑ b ∈ B, ∑ a ∈ A, f a b c := by
  calc
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, f a b c := sum_congr rfl fun a ha => sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, f a b c := sum_comm
    _ = _ := sum_congr rfl fun c hc => sum_comm

theorem typeIIShared_sum_five_last_pair {α β γ δ ε ζ : Type*} [AddCommMonoid ζ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ) (E : Finset ε)
    (f : α → β → γ → δ → ε → ζ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, f a b c d e) =
      ∑ e ∈ E, ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d e := by
  classical
  calc
    _ = ∑ p ∈ A ×ˢ B, ∑ q ∈ C ×ˢ D, ∑ e ∈ E, f p.1 p.2 q.1 q.2 e := by
      simp only [sum_product]
    _ = ∑ e ∈ E, ∑ q ∈ C ×ˢ D, ∑ p ∈ A ×ˢ B, f p.1 p.2 q.1 q.2 e :=
      typeIIShared_sum_three_reverse (A ×ˢ B) (C ×ˢ D) E _
    _ = _ := by simp only [sum_product]

end Erdos287.PairPrimeMoment
