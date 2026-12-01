module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset
open scoped Classical

theorem typeIIShared_finite_cover_sum_le {α β γ : Type*}
    (S : Finset α) (L : α → Finset β) (E : Finset γ)
    (F : α → β → Prop) (P : γ → α → β → Prop)
    (a : α → β → ℝ)
    (ha : ∀ z ∈ S, ∀ d ∈ L z, 0 ≤ a z d)
    (hcover : ∀ z ∈ S, ∀ d ∈ L z, F z d → a z d ≠ 0 → ∃ e ∈ E, P e z d) :
    (∑ z ∈ S, ∑ d ∈ (L z).filter (F z), a z d) ≤
      ∑ e ∈ E, ∑ z ∈ S, ∑ d ∈ (L z).filter (P e z), a z d := by
  classical
  have hpoint (z : α) (hz : z ∈ S) (d : β) (hd : d ∈ L z) :
      (if F z d then a z d else 0) ≤ ∑ e ∈ E, if P e z d then a z d else 0 := by
    by_cases hf : F z d
    · rw [if_pos hf]
      by_cases haz : a z d = 0
      · simp only [haz, ite_self, sum_const_zero, le_refl]
      · obtain ⟨e, he, hp⟩ := hcover z hz d hd hf haz
        calc
          _ = (if P e z d then a z d else 0) := (if_pos hp).symm
          _ ≤ _ := single_le_sum (s := E) (f := fun e : γ => if P e z d then a z d else 0)
            (fun e he => by split_ifs <;> first | exact ha z hz d hd | exact le_rfl) he
    · rw [if_neg hf]
      exact sum_nonneg fun e he => by split_ifs <;> first | exact ha z hz d hd | exact le_rfl
  calc
    _ ≤ ∑ z ∈ S, ∑ d ∈ L z, ∑ e ∈ E, if P e z d then a z d else 0 := by
      simp only [sum_filter]
      exact sum_le_sum fun z hz => sum_le_sum fun d hd => hpoint z hz d hd
    _ = ∑ z ∈ S, ∑ e ∈ E, ∑ d ∈ L z, if P e z d then a z d else 0 := by
      exact sum_congr rfl fun z hz => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [sum_filter]

end Erdos287.PairPrimeMoment
