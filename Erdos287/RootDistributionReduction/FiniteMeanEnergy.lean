import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def finiteComplexMean {α : Type*} (S : Finset α) (f : α → ℂ) : ℂ := (S.card : ℂ)⁻¹ * ∑ x ∈ S, f x

theorem sum_eq_card_smul_mean {α : Type*} (S : Finset α) (f : α → ℂ) (hS : S.Nonempty) :
    (∑ x ∈ S, f x) = (S.card : ℝ) • finiteComplexMean S f := by
  have hcard : (S.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hS).ne'
  simp only [finiteComplexMean, Complex.real_smul, Complex.ofReal_natCast]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- The finite principal-character projection has its exact energy loss. -/
theorem finite_centered_energy {α : Type*} (S : Finset α) (f : α → ℂ) (hS : S.Nonempty) :
    (∑ x ∈ S, ‖f x - finiteComplexMean S f‖ ^ (2 : ℕ)) =
      (∑ x ∈ S, ‖f x‖ ^ (2 : ℕ)) - (S.card : ℝ) * ‖finiteComplexMean S f‖ ^ (2 : ℕ) := by
  let μ := finiteComplexMean S f
  have hcross : (∑ x ∈ S, inner ℝ (f x) μ) = (S.card : ℝ) * ‖μ‖ ^ (2 : ℕ) := by
    rw [← sum_inner, sum_eq_card_smul_mean S f hS, real_inner_smul_left, real_inner_self_eq_norm_sq]
  change (∑ x ∈ S, ‖f x - μ‖ ^ (2 : ℕ)) = _
  simp_rw [norm_sub_sq_real]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcross]
  ring

theorem finite_centered_energy_le {α : Type*} (S : Finset α) (f : α → ℂ) (hS : S.Nonempty) :
    (∑ x ∈ S, ‖f x - finiteComplexMean S f‖ ^ (2 : ℕ)) ≤ ∑ x ∈ S, ‖f x‖ ^ (2 : ℕ) := by
  rw [finite_centered_energy S f hS]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end

end Erdos287.PairPrimeMoment
