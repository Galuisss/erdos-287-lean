import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.PointBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeISquareDivisorTail_wide_power_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {Y D : ℕ}
    (hY : (Y : ℝ) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (hD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ)) :
    N ^ (100 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ + D) ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have h3 : (3 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hX3 : (3 : ℝ) ≤ N ^ typeISmoothingExponent := h3.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent]))
  have hK : N ^ typeISmoothingExponent / 2 ≤ (⌊N ^ typeISmoothingExponent⌋₊ : ℝ) := by
    have hf := Nat.lt_floor_add_one (N ^ typeISmoothingExponent)
    linarith only [hf, hX3]
  have hK0 : (0 : ℝ) < ⌊N ^ typeISmoothingExponent⌋₊ :=
    (div_pos (Real.rpow_pos_of_pos hN0 _) (by norm_num)).trans_le hK
  have hfrac : (Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ ≤
      2 * N ^ (1 + 2 / (10 : ℝ) ^ 18 - typeISmoothingExponent) := by
    apply (div_le_iff₀ hK0).mpr
    have hm := mul_le_mul_of_nonneg_left hK
      (show 0 ≤ 2 * N ^ (1 + 2 / (10 : ℝ) ^ 18 - typeISmoothingExponent) by positivity)
    have he : 2 * N ^ (1 + 2 / (10 : ℝ) ^ 18 - typeISmoothingExponent) * (N ^ typeISmoothingExponent / 2) =
        N ^ (1 + 2 / (10 : ℝ) ^ 18) := by
      calc
        _ = N ^ (1 + 2 / (10 : ℝ) ^ 18 - typeISmoothingExponent) * N ^ typeISmoothingExponent := by ring
        _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
    rw [he] at hm
    exact hY.trans hm
  have hD' : (D : ℝ) ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18 - typeISmoothingExponent) := hD.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent]))
  calc
    _ ≤ N ^ (100 / (10 : ℝ) ^ 18) * (3 * N ^ (1 + 2 / (10 : ℝ) ^ 18 - typeISmoothingExponent)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hfrac, hD']) (Real.rpow_nonneg hN0.le _)
    _ = 3 * N ^ (1 - typeISmoothingExponent + 102 / (10 : ℝ) ^ 18) := by
      rw [mul_left_comm, ← Real.rpow_add hN0]; congr 1; ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 - typeISmoothingExponent + 102 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end

end Erdos287.PairPrimeMoment
