import Erdos287.ClassicalDI.IntervalMean.RecursionArithmetic

/-! Power comparisons for the fixed real-scale interval recurrence. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] d epsilon exchangeDyadicFactor

theorem recursionWeight_pos {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    0 < recursionWeight L P :=
  div_pos (Real.rpow_pos_of_pos hL _) hP

theorem recursion_power_decomposition {L : ℝ} (hL : 0 < L) :
    L ^ (2 - 2 * d) = L * L ^ (1 - 2 * d) := by
  calc
    _ = L ^ (1 + (1 - 2 * d)) := by congr 1; ring
    _ = L ^ (1 : ℝ) * L ^ (1 - 2 * d) := Real.rpow_add hL _ _
    _ = _ := by rw [Real.rpow_one]

theorem recursion_center_identity {L P : ℝ} (hL : 0 < L) (hP : 0 < P) :
    P * recursionWeight L P / L = L ^ (1 - 2 * d) := by
  unfold recursionWeight
  rw [recursion_power_decomposition hL]
  field_simp

theorem recursionWeight_ge_one {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P) (hPL : P ≤ L) :
    1 ≤ recursionWeight L P := by
  apply (le_div_iff₀ hP).mpr
  have hpow : L ^ (1 : ℝ) ≤ L ^ (2 - 2 * d) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  rw [Real.rpow_one] at hpow
  simpa only [one_mul] using hPL.trans hpow

theorem recursionWeight_le_square {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    recursionWeight L P ≤ L ^ (2 : ℕ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : L ^ (2 - 2 * d) ≤ L ^ ((2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  rw [Real.rpow_natCast] at hp
  exact (div_le_self (Real.rpow_nonneg hL0.le _) hP).trans hp

theorem recursion_center_le_level {L : ℝ} (hL : 1 ≤ L) : L ^ (1 - 2 * d) ≤ L := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hL (show 1 - 2 * d ≤ 1 by have := d_pos; linarith)

theorem recursionWeight_le_level_of_high {L P : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hhigh : L ^ (1 - 2 * d) ≤ P) : recursionWeight L P ≤ L := by
  apply (div_le_iff₀ hP).mpr
  rw [recursion_power_decomposition hL]
  exact mul_le_mul_of_nonneg_left hhigh hL.le

theorem recursionWeight_mono {L L' P : ℝ} (hLp : 0 < L') (hLL : L' ≤ L) (hP : 0 < P) :
    recursionWeight L' P ≤ recursionWeight L P := by
  unfold recursionWeight
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hLp.le hLL (by norm_num [d])) hP.le

theorem recursion_logarithmic_bound {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) :
    1 + Real.log (2 * recursionWeight L P) ≤ 1 + 3 * Real.log (2 * L) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY0 := recursionWeight_pos hL0 hP0
  have hy := Real.log_le_log hY0 (recursionWeight_le_square hL hP)
  rw [Real.log_pow] at hy
  norm_num only [Nat.cast_ofNat] at hy
  have hlogL := Real.log_nonneg hL
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne']
  linarith

theorem exchangedLevel_ge_frequency {L P : ℝ} (hL : 0 < L) (hP : 1 ≤ P)
    (hlow : P ≤ L ^ (1 - 2 * d)) (i : Fin 18) :
    1 ≤ exchangedLevel L i ∧ P ≤ exchangedLevel L i := by
  have hC0 : 0 ≤ L ^ (1 - 2 * d) := Real.rpow_nonneg hL.le _
  have hp : (1 : ℝ) ≤ 2 ^ i.val := one_le_pow₀ (by norm_num)
  have hc : L ^ (1 - 2 * d) ≤ exchangedLevel L i :=
    le_mul_of_one_le_left hC0 hp
  exact ⟨hP.trans (hlow.trans hc), hlow.trans hc⟩

theorem exchangedLevel_ratio_power {L : ℝ} (hL : 0 < L) (i : Fin 18) :
    (exchangedLevel L i / L) ^ (5 * d) ≤
      exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))) := by
  have hr : exchangedLevel L i / L = (2 : ℝ) ^ i.val * L ^ (-(2 * d)) := by
    have he : L ^ (1 - 2 * d) = L * L ^ (-(2 * d)) := by
      calc
        _ = L ^ (1 + (-(2 * d))) := by congr 1
        _ = L ^ (1 : ℝ) * L ^ (-(2 * d)) := Real.rpow_add hL _ _
        _ = _ := by rw [Real.rpow_one]
    unfold exchangedLevel
    rw [he]
    field_simp
  have hi : (2 : ℝ) ^ i.val ≤ exchangeDyadicFactor := by
    unfold exchangeDyadicFactor
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hr, Real.mul_rpow (by positivity) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
  have he : -(2 * d) * (5 * d) = -(10 * d ^ (2 : ℕ)) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hi (by have := d_pos; positivity))
    (Real.rpow_nonneg hL.le _)

end

end Erdos287.ClassicalDI.IntervalMean
