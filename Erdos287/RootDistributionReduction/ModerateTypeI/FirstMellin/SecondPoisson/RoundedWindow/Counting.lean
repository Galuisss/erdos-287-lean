module

public import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem secondHRoundIndex_log_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ((secondHRoundIndex Y + 1 : ℕ) : ℝ) ≤ 1 + 2 * Real.log Y := by
  have hn : ⌊Y⌋₊ ≠ 0 := by
    have hh : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hY)
    omega
  have hp : (2 : ℝ) ^ secondHRoundIndex Y ≤ Y := by
    apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ Y))
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hp
  rw [Real.log_pow] at hl
  have hl₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh
    linarith
  have hm := mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (secondHRoundIndex Y) :
    (0 : ℝ) ≤ secondHRoundIndex Y)
  rw [Nat.cast_add, Nat.cast_one]
  linarith

end
end Erdos287.PairPrimeMoment
