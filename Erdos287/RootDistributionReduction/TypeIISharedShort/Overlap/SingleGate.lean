module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset
open scoped Classical

theorem typeIIShared_single_gate_sum {α β : Type*} [AddCommMonoid β]
    (S : Finset α) (P : α → Prop) (a : α) (ha : a ∈ S) (hPa : P a)
    (huniq : ∀ b ∈ S, P b → b = a) (f : α → β) :
    (∑ b ∈ S, if P b then f b else 0) = f a := by
  rw [sum_eq_single a]
  · exact ite_eq_left hPa
  · intro b hb hba
    exact ite_eq_right fun hp => hba (huniq b hb hp)
  · intro hnot
    exact (hnot ha).elim

theorem typeIIShared_norm_sum_single_gate {α G : Type*} [NormedAddCommGroup G]
    (S : Finset α) (P : α → Prop)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, P a → P b → a = b) (f : α → G) :
    (∑ a ∈ S, if P a then ‖f a‖ else 0) = ‖∑ a ∈ S, if P a then f a else 0‖ := by
  by_cases h : ∃ a ∈ S, P a
  · obtain ⟨a, ha, hp⟩ := h
    rw [typeIIShared_single_gate_sum S P a ha hp (fun b hb hpb => huniq b hb a ha hpb hp) f,
      typeIIShared_single_gate_sum S P a ha hp (fun b hb hpb => huniq b hb a ha hpb hp)
        (fun b => ‖f b‖)]
  · have hn : ∀ a ∈ S, ¬ P a := fun a ha hp => h ⟨a, ha, hp⟩
    have h₁ : (∑ a ∈ S, if P a then ‖f a‖ else 0) = 0 := by
      exact sum_eq_zero fun a ha => ite_eq_right (hn a ha)
    have h₂ : (∑ a ∈ S, if P a then f a else 0) = 0 := by
      exact sum_eq_zero fun a ha => ite_eq_right (hn a ha)
    rw [h₁, h₂, norm_zero]

end Erdos287.PairPrimeMoment
