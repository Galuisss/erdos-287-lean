import Erdos287.RootDistributionReduction.FiniteMeanEnergy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem finset_sum_eq_subtype_sum {α β : Type*} [AddCommMonoid β]
    (S : Finset α) (F : α → β) :
    (∑ x ∈ S, F x) = ∑ x : {a // a ∈ S}, F x.val := by
  classical
  calc
    _ = ∑ x ∈ S.attach, F x.val := (sum_attach S F).symm
    _ = _ := sum_congr (by ext x; simp) (fun _ _ ↦ rfl)

theorem finset_pair_sum_eq_subtype_sum {α β γ : Type*} [AddCommMonoid γ]
    (S : Finset α) (T : Finset β) (F : α → β → γ) :
    (∑ a ∈ S, ∑ b ∈ T, F a b) =
      ∑ a : {x // x ∈ S}, ∑ b : {x // x ∈ T}, F a.val b.val := by
  classical
  calc
    _ = ∑ a : {x // x ∈ S}, ∑ b ∈ T, F a.val b := finset_sum_eq_subtype_sum S _
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      exact finset_sum_eq_subtype_sum T _

theorem finite_good_pair_sum {α : Type*} (P : Finset α) (Good : α → Prop)
    [DecidablePred Good] (F : α → α → ℂ)
    (hF : ∀ a ∈ P, ∀ b ∈ P, ¬(Good a ∧ Good b) → F a b = 0) :
    (∑ a ∈ P, ∑ b ∈ P, F a b) =
      ∑ a : {x // x ∈ P.filter Good}, ∑ b : {x // x ∈ P.filter Good}, F a.val b.val := by
  classical
  calc
    _ = ∑ a ∈ P.filter Good, ∑ b ∈ P, F a b := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hnot
      apply sum_eq_zero
      intro b hb
      exact hF a ha b hb (fun h ↦ hnot (mem_filter.mpr ⟨ha, h.1⟩))
    _ = ∑ a ∈ P.filter Good, ∑ b ∈ P.filter Good, F a b := by
      apply sum_congr rfl
      intro a ha
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb hnot
      exact hF a (mem_filter.mp ha).1 b hb (fun h ↦ hnot (mem_filter.mpr ⟨hb, h.2⟩))
    _ = ∑ a : {x // x ∈ P.filter Good}, ∑ b ∈ P.filter Good, F a.val b :=
      finset_sum_eq_subtype_sum _ _
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      exact finset_sum_eq_subtype_sum _ _

end

end Erdos287.PairPrimeMoment
