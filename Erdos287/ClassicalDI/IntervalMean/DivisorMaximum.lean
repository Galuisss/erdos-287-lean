import Erdos287.ClassicalDI.IntervalMean.DivisorBound
import Mathlib.Data.Finset.Lattice.Fold

/-! Concrete finite divisor maxima and their closed initial-estimate budget. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

def divisorMaximum (K : ℕ) : ℕ := (Icc 1 K).sup (fun n => n.divisors.card)

theorem divisor_card_le_maximum {n K : ℕ} (hn : 0 < n) (hnK : n ≤ K) :
    n.divisors.card ≤ divisorMaximum K := by
  unfold divisorMaximum
  exact le_sup (f := fun n : ℕ => n.divisors.card) (mem_Icc.mpr ⟨hn, hnK⟩)

theorem divisorMaximum_le_small_power (K : ℕ) :
    (divisorMaximum K : ℝ) ≤ divisorConstant * (K : ℝ) ^ (2 * v) := by
  classical
  by_cases hK : K = 0
  · subst K
    simp only [divisorMaximum, Icc_eq_empty_of_lt (by omega : 0 < 1), sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    change (0 : ℝ) ≤ divisorConstant * (0 : ℝ) ^ (2 * v)
    unfold divisorConstant
    exact mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _)
  · have hne : (Icc 1 K).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hK⟩⟩
    obtain ⟨n, hn, he⟩ := sup_mem_of_nonempty (f := fun n : ℕ => n.divisors.card) hne
    have hn' := mem_Icc.mp hn
    rw [show divisorMaximum K = n.divisors.card from he.symm]
    exact (divisor_card_small_power hn'.1).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn'.2) (by have := v_pos; positivity))
        (Real.rpow_nonneg (by norm_num) _))

theorem divisorConstant_square_initial_budget :
    divisorConstant ^ (2 : ℕ) ≤ (2 / v) ^ ((2 : ℝ) ^ (1 / v + 1)) := by
  have hv : v ≤ 1 := by norm_num [v]
  have hv0 := v_pos
  have he : (divisorOrder : ℝ) = 1 / v := by unfold divisorOrder v; norm_num
  have hbase : (2 : ℝ) ≤ 2 / v := (le_div_iff₀ hv0).mpr (by linarith)
  have hpow : ((2 : ℝ) ^ divisorOrder) * 2 = (2 : ℝ) ^ (1 / v + 1) := by
    rw [← Real.rpow_natCast, he, Real.rpow_add (by norm_num), Real.rpow_one]
  unfold divisorConstant
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  rw [hpow]
  exact Real.rpow_le_rpow (by norm_num) hbase (Real.rpow_nonneg (by norm_num) _)

theorem initialConstant_covers_divisors :
    Real.exp (10 ^ 9) * (10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ) ≤ initialConstant := by
  exact mul_le_mul_of_nonneg_left divisorConstant_square_initial_budget (by have := v_pos; positivity)

end
end Erdos287.ClassicalDI.IntervalMean
