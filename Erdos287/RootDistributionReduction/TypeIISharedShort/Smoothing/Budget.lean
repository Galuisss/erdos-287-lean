import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIIShared_product_smoothing_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (Y B : ℕ)
    (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) (hB : (B : ℝ) ≤ N ^ (1 / 2 : ℝ)) :
    N ^ (8 / (10 : ℝ) ^ 18) *
      (2 * (typeILongWidth N Y + 1) * (1 + Real.log B) + 2 * B) ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
  let ω : ℝ := 1 / (10 : ℝ) ^ 18
  let a := N ^ ω
  let E := 1 + ω - typeISmoothingExponent
  let t := N ^ E
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have ha1 : 1 ≤ a := Real.one_le_rpow hN1 (by dsimp [ω]; positivity)
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by norm_num [E, ω, typeISmoothingExponent])
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have h6 : (6 : ℝ) ≤ a := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hw : typeILongWidth N Y ≤ t := by
    calc
      _ ≤ N ^ (1 + ω) * N ^ (-typeISmoothingExponent) :=
        mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg hN0.le _)
      _ = _ := by dsimp only [t, E]; rw [← Real.rpow_add hN0]; congr 1
  have hBt : (B : ℝ) ≤ t := hB.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [E, ω, typeISmoothingExponent]))
  have hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) := hB.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hL0 : 0 ≤ 1 + Real.log B := by linarith only [Real.log_natCast_nonneg B]
  have hL : 1 + Real.log B ≤ a := by
    have hh := typeI_log_interval_budget_M26 hN B hBN
    change 4 * (1 + Real.log B) ≤ a at hh
    linarith only [hh, hL0]
  have hinside : 2 * (typeILongWidth N Y + 1) * (1 + Real.log B) + 2 * B ≤ t * a * a := by
    have hw' : typeILongWidth N Y + 1 ≤ 2 * t := by linarith only [hw, ht1]
    have hw0 : 0 ≤ 2 * (typeILongWidth N Y + 1) := by unfold typeILongWidth; positivity
    have h₁ : 2 * (typeILongWidth N Y + 1) * (1 + Real.log B) ≤ 4 * t * a := by
      calc
        _ ≤ (2 * (2 * t)) * a :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw' (by norm_num)) hL hL0 (by positivity)
        _ = _ := by ring
    have h₂ : 2 * (B : ℝ) ≤ 2 * t * a :=
      (mul_le_mul_of_nonneg_left hBt (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) ha1)
    calc
      _ ≤ 6 * t * a := by linarith only [h₁, h₂]
      _ = 6 * (t * a) := by ring
      _ ≤ a * (t * a) := mul_le_mul_of_nonneg_right h6 (mul_nonneg ht0 ha0)
      _ = _ := by ring
  calc
    _ ≤ N ^ (8 / (10 : ℝ) ^ 18) * (t * a * a) :=
      mul_le_mul_of_nonneg_left hinside (Real.rpow_nonneg hN0.le _)
    _ = N ^ (1 - typeISmoothingExponent + 11 / (10 : ℝ) ^ 18) := by
      dsimp only [t, a, E, ω]
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end
end Erdos287.PairPrimeMoment
