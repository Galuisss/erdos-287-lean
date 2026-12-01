import Erdos287.HolomorphicPoincare.WeightTwoSeries
import Mathlib.Algebra.BigOperators.Module

/-! Exact finite Abel completion for the weight-two reciprocal phases. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open Finset

def completionBudget (q : ℕ) (n : ℤ) : ℝ :=
  (3 + 2 * Real.log q) *
    ((q.divisors.card : ℝ) * Real.sqrt (q.gcd n.natAbs) * Real.sqrt q)

/-- Genuine weighted reciprocal completion, with the complete discrete variation of the supplied
weight. This is valid for arbitrary positive modulus and integral seed frequency. -/
theorem norm_weighted_reciprocal_le (q : ℕ) [NeZero q] (n : ℤ) (W : ℕ → ℂ) :
    ‖∑ j ∈ range q, Kloosterman.reciprocalPhase q n (j : ZMod q) * W j‖ ≤
      completionBudget q n * (‖W (q - 1)‖ +
        ∑ j ∈ range (q - 1), ‖W (j + 1) - W j‖) := by
  let a : ℕ → ℂ := fun j => Kloosterman.reciprocalPhase q n (j : ZMod q)
  have hB (L : ℕ) (hL : L ≤ q) : ‖∑ j ∈ range L, a j‖ ≤ completionBudget q n := by
    simpa only [Kloosterman.incompleteReciprocal, Int.cast_zero, zero_add, a, completionBudget]
      using Kloosterman.incompleteReciprocal_norm_le_weil q n 0 L hL
  have hidentity := Finset.sum_range_by_parts' a W q
  simp only [smul_eq_mul] at hidentity
  rw [hidentity]
  calc
    _ ≤ ‖(∑ j ∈ range q, a j) * W (q - 1)‖ +
        ‖∑ i ∈ range (q - 1), (∑ j ∈ range (i + 1), a j) * (W (i + 1) - W i)‖ :=
      norm_sub_le _ _
    _ ≤ completionBudget q n * ‖W (q - 1)‖ +
        ∑ i ∈ range (q - 1), completionBudget q n * ‖W (i + 1) - W i‖ := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB q le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]

end

end Erdos287.HolomorphicPoincare
