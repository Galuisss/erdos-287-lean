module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_finite_error_bound (T : Finset (ℕ × ℕ)) (U V : Finset ℕ)
    (F : ℕ × ℕ → ℂ) (E : ℕ × ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ p ∈ T, ‖F p‖ ≤ C)
    (hT : ∀ p ∈ T, F p ≠ 0 → E p ≠ 0 → p ∈ U ×ˢ V) :
    ‖∑ p ∈ T, F p * (E p : ℂ)‖ ≤ C * ∑ v ∈ V, ∑ u ∈ U, |E (u, v)| := by
  classical
  let B := T.filter fun p => F p ≠ 0 ∧ E p ≠ 0
  have hs : B ⊆ U ×ˢ V := fun p hp =>
    hT p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have he : (∑ p ∈ T, F p * (E p : ℂ)) = ∑ p ∈ B, F p * (E p : ℂ) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    by_cases hf : F p = 0
    · simp only [hf, zero_mul]
    · have hz : E p = 0 := by
        by_contra hz
        exact hnot (mem_filter.mpr ⟨hp, hf, hz⟩)
      simp only [hz, Complex.ofReal_zero, mul_zero]
  rw [he]
  calc
    _ ≤ ∑ p ∈ B, ‖F p * (E p : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ B, C * |E p| := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF p (mem_filter.mp hp).1) (abs_nonneg _)
    _ = C * ∑ p ∈ B, |E p| := (mul_sum _ _ _).symm
    _ ≤ C * ∑ p ∈ U ×ˢ V, |E p| :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)) hC
    _ = _ := by rw [sum_product, sum_comm]

end Erdos287.PairPrimeMoment
