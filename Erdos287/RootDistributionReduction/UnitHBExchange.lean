import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

variable {α β : Type*}

theorem sum_weighted_four (S : Finset α) (c f₁ f₂ f₃ f₄ : α → ℂ) :
    (∑ a ∈ S, c a * (4 * f₁ a - 6 * f₂ a + 4 * f₃ a - f₄ a)) =
      4 * (∑ a ∈ S, c a * f₁ a) - 6 * (∑ a ∈ S, c a * f₂ a) +
        4 * (∑ a ∈ S, c a * f₃ a) - ∑ a ∈ S, c a * f₄ a := by
  calc
    _ = ∑ a ∈ S, (4 * (c a * f₁ a) - 6 * (c a * f₂ a) + 4 * (c a * f₃ a) - c a * f₄ a) :=
      sum_congr rfl (fun a ha ↦ by ring)
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]

theorem sum_weighted_sum_exchange (S : Finset α) (T : Finset β) (c : α → ℂ) (F : α → β → ℂ) :
    (∑ a ∈ S, c a * ∑ b ∈ T, F a b) = ∑ b ∈ T, ∑ a ∈ S, c a * F a b := by
  simp_rw [mul_sum]
  exact sum_comm

theorem finite_HB_four_exchange (S : Finset α) (T : Finset β) (c : α → ℂ)
    (F₁ F₂ F₃ F₄ : α → β → ℂ) :
    (∑ a ∈ S, c a * ∑ b ∈ T, (4 * F₁ a b - 6 * F₂ a b + 4 * F₃ a b - F₄ a b)) =
      ∑ b ∈ T, (4 * (∑ a ∈ S, c a * F₁ a b) - 6 * (∑ a ∈ S, c a * F₂ a b) +
        4 * (∑ a ∈ S, c a * F₃ a b) - ∑ a ∈ S, c a * F₄ a b) := by
  rw [sum_weighted_sum_exchange]
  exact sum_congr rfl (fun b hb ↦ sum_weighted_four S c _ _ _ _)

end

end Erdos287.PairPrimeMoment
