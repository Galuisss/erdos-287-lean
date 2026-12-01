import Erdos287.FactorableUpper.SeparatedBox

/-! Exact partition of a finite prime-tuple sum by its dyadic boxes. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

theorem sum_tupleBoxIndicator {j C : ℕ} (p : Fin j → ℕ)
    (hp : ∀ i, dyadicIndex (p i) < C) :
    (∑ b : Fin j → Fin C, tupleBoxIndicator (fun i => b i) p) = 1 := by
  let b₀ (i : Fin j) : Fin C := ⟨dyadicIndex (p i), hp i⟩
  rw [sum_eq_single b₀]
  · simp [tupleBoxIndicator, b₀]
  · intro b hb hne
    have hnot : ¬∀ i, dyadicIndex (p i) = (b i : ℕ) := by
      intro h
      apply hne
      funext i
      exact Fin.ext (h i).symm
    exact if_neg hnot
  · simp

theorem prime_tuple_box_partition {j : ℕ} (P : Finset ℕ) {N : ℝ}
    (hPN : ∀ p ∈ P, (p : ℝ) ≤ N) (F : (Fin j → P) → ℂ) :
    (∑ p : Fin j → P, F p) =
      ∑ b : Fin j → Fin (dyadicCount N), ∑ p : Fin j → P,
        tupleBoxIndicator (fun i => b i) (fun i => p i) * F p := by
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_mul, sum_tupleBoxIndicator _ (fun i => dyadicIndex_lt_count (hPN _ (p i).property)), one_mul]

end

end Erdos287.FactorableUpper
