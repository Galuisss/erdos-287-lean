import Erdos287.RootDistributionReduction.GammaDispersion.ProgressionBounds
import Erdos287.ProgressionDivisors.Counting

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped Classical SchwartzMap

theorem residueClass_Icc_card (Y q a : ℕ) [NeZero q] :
    (((Icc 0 Y).filter (fun u : ℕ ↦ (u : ZMod q) = (a : ZMod q))).card : ℝ) ≤
      (Y : ℝ) / q + 2 := by
  let S := (Ioc 0 Y).filter (fun u : ℕ ↦ (u : ZMod q) = (a : ZMod q))
  have hsub : (Icc 0 Y).filter (fun u : ℕ ↦ (u : ZMod q) = (a : ZMod q)) ⊆ insert 0 S := by
    intro u hu
    by_cases h0 : u = 0
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h0, (mem_Icc.mp (mem_filter.mp hu).1).2⟩,
          (mem_filter.mp hu).2⟩))
  have hc : S.card ≤ Y / q + 1 := by
    simpa only [S, zero_add, one_dvd, and_true, Nat.lcm_one_right] using
      ProgressionDivisors.progression_divisor_card 0 Y q 1 (a : ZMod q)
  have hcard := (card_le_card hsub).trans ((card_insert_le 0 S).trans (Nat.add_le_add_right hc 1))
  calc
    _ ≤ ((Y / q + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by
      push_cast
      linarith only [Nat.cast_div_le (m := Y) (n := q) (α := ℝ)]

theorem schwartz_progression_count (ψ : 𝓢(ℝ, ℂ)) (Y q a : ℕ) [NeZero q]
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (hbound : ∀ u ∈ Icc 0 Y, ‖ψ u‖ ≤ 1) :
    ‖Poisson.progression ψ q a‖ ≤ (Y : ℝ) / q + 2 := by
  rw [schwartz_progression_finite_nat ψ Y q a hψ]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u ∈ Icc 0 Y, if (u : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro u hu
      split_ifs
      · exact hbound u hu
      · exact (norm_zero : ‖(0 : ℂ)‖ = 0).le
    _ = (((Icc 0 Y).filter (fun u : ℕ ↦ (u : ZMod q) = (a : ZMod q))).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := residueClass_Icc_card Y q a

theorem schwartz_progression_error_count (ψ : 𝓢(ℝ, ℂ)) (Y q a : ℕ) [NeZero q]
    (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (hbound : ∀ u ∈ Icc 0 Y, ‖ψ u‖ ≤ 1) {J : ℝ}
    (hI : (∫ x : ℝ, ‖ψ x‖) ≤ J) :
    ‖Poisson.progression ψ q a - (q : ℂ)⁻¹ * (∫ x : ℝ, ψ x)‖ ≤
      ((Y : ℝ) + J) / q + 2 := by
  apply (norm_sub_le _ _).trans
  have hmain : ‖(q : ℂ)⁻¹ * (∫ x : ℝ, ψ x)‖ ≤ J / q := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hI) (by positivity)).trans_eq
    ring
  apply (add_le_add (schwartz_progression_count ψ Y q a hψ hbound) hmain).trans_eq
  ring

end

end Erdos287.PairPrimeMoment
