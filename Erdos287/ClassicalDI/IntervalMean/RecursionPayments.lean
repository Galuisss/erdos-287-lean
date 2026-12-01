import Erdos287.ClassicalDI.IntervalMean.RecursionGeometry
import Erdos287.ClassicalDI.IntervalMean.RecursionContraction
import Erdos287.ClassicalDI.Threshold.IntervalConstants

/-! Initial and additive payments for the fixed interval recurrence. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] d epsilon initialConstant averageConstant recursionThreshold

theorem initial_small_scale_payment {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L) (hY : 0 ≤ Y) (hYL : Y ≤ L ^ (2 : ℕ)) (hLR : L ≤ recursionThreshold) :
    initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := initialConstant_pos
  have hB := averageConstant_pos
  have hR : 1 ≤ recursionThreshold := hL.trans hLR
  have hprod : 2 * L * P * Y ≤ 2 * L ^ (4 : ℕ) := by
    calc
      _ ≤ 2 * L * L * L ^ (2 : ℕ) := by gcongr
      _ = _ := by ring
  have hfactor : (2 * L * P * Y) ^ epsilon ≤ 2 * L := by
    apply (Real.rpow_le_rpow (by positivity) hprod epsilon_pos.le).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hL0.le _),
      ← Real.rpow_natCast_mul hL0.le]
    have htwo : (2 : ℝ) ^ epsilon ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [epsilon, d] : epsilon ≤ 1)
    have hfour : L ^ ((4 : ℝ) * epsilon) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num [epsilon, d] : (4 : ℝ) * epsilon ≤ 1)
    convert mul_le_mul htwo hfour (by positivity) (by norm_num) using 1 <;> norm_num
  have hsq : L ≤ L ^ (2 : ℕ) := le_self_pow₀ hL (by decide)
  have hsum : L + P + Y ≤ 3 * L ^ (2 : ℕ) := by linarith
  have hrough : initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      6 * initialConstant * L ^ (3 : ℕ) * P := by
    calc
      _ ≤ initialConstant * (2 * L) * P * (3 * L ^ (2 : ℕ)) := by gcongr
      _ = _ := by ring
  have hL3 : L ^ (3 : ℕ) ≤ recursionThreshold ^ (4 : ℕ) :=
    (pow_le_pow_left₀ hL0.le hLR _).trans (pow_le_pow_right₀ hR (by decide))
  have hpay : 6 * initialConstant * L ^ (3 : ℕ) ≤ averageConstant / 2 := by
    apply le_trans _ Threshold.initial_recursion_base_payment
    calc
      _ ≤ 6 * initialConstant * recursionThreshold ^ (4 : ℕ) := by gcongr
      _ ≤ 10 * initialConstant * recursionThreshold ^ (4 : ℕ) := by gcongr; norm_num
  have hgrowth : 1 ≤ L ^ (1 + 4 * d) := Real.one_le_rpow hL (by have := d_pos; positivity)
  exact hrough.trans ((mul_le_mul_of_nonneg_right hpay (by linarith)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hgrowth) (by linarith)))

theorem initial_high_frequency_payment {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L) (hY : 0 ≤ Y) (hYL : Y ≤ L) :
    initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := initialConstant_pos
  have hprod : 2 * L * P * Y ≤ 2 * L ^ (3 : ℕ) := by
    calc
      _ ≤ 2 * L * L * L := by gcongr
      _ = _ := by ring
  have hfactor : (2 * L * P * Y) ^ epsilon ≤ 2 * L ^ (3 * epsilon) := by
    apply (Real.rpow_le_rpow (by positivity) hprod epsilon_pos.le).trans
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hL0.le _),
      ← Real.rpow_natCast_mul hL0.le]
    have htwo : (2 : ℝ) ^ epsilon ≤ 2 := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [epsilon, d] : epsilon ≤ 1))
    convert mul_le_mul_of_nonneg_right htwo
      (Real.rpow_nonneg hL0.le (3 * epsilon)) using 1 <;> norm_num
  have hsum : L + P + Y ≤ 3 * L := by linarith
  have hrough : initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y) ≤
      6 * initialConstant * L ^ (1 + 3 * epsilon) * P := by
    calc
      _ ≤ initialConstant * (2 * L ^ (3 * epsilon)) * P * (3 * L) := by gcongr
      _ = 6 * initialConstant * (L ^ (1 : ℝ) * L ^ (3 * epsilon)) * P := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hL0]
  have hexp : L ^ (1 + 3 * epsilon) ≤ L ^ (1 + 4 * d) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num [epsilon, d])
  calc
    _ ≤ 6 * initialConstant * L ^ (1 + 3 * epsilon) * P := hrough
    _ ≤ 6 * initialConstant * L ^ (1 + 4 * d) * P := by gcongr
    _ ≤ _ := by gcongr; exact Threshold.initial_high_P_payment

theorem additive_power_payment {L : ℝ} (hL : 1 ≤ L) :
    exchangeConstant * (1 + 3 * Real.log (2 * L)) * (3 * L) ≤
      (10 * exchangeConstant / d) * L ^ (1 + 4 * d) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := exchangeConstant_pos
  have hd := d_pos
  have hb := logarithmic_budget_le_power hL (by positivity : 0 < 4 * d)
    (by norm_num [d] : 4 * d ≤ 1)
  calc
    _ ≤ exchangeConstant * ((10 / (4 * d)) * L ^ (4 * d)) * (3 * L) := by gcongr
    _ = ((15 / 2 : ℝ) * exchangeConstant / d) * (L ^ (1 : ℝ) * L ^ (4 * d)) := by rw [Real.rpow_one]; ring
    _ = ((15 / 2 : ℝ) * exchangeConstant / d) * L ^ (1 + 4 * d) := by rw [← Real.rpow_add hL0]
    _ ≤ _ := by gcongr; norm_num

theorem recursion_additive_payment {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        ((L + P + L ^ (1 - 2 * d)) * P) ≤
      (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hC := exchangeConstant_pos
  have hB := averageConstant_pos
  have hsum : L + P + L ^ (1 - 2 * d) ≤ 3 * L := by
    linarith [recursion_center_le_level hL]
  have hlog := recursion_logarithmic_bound hL hP
  have hlog3 : 0 ≤ 1 + 3 * Real.log (2 * L) := by
    have h := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * L)
    linarith
  calc
    _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) * (3 * L * P) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le)
        (mul_le_mul_of_nonneg_right hsum (by linarith))
      · exact mul_nonneg (by positivity [Real.rpow_nonneg hL0.le (1 - 2 * d)]) (by linarith)
      · exact mul_nonneg hC.le hlog3
    _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) * (3 * L)) * P := by ring
    _ ≤ ((10 * exchangeConstant / d) * L ^ (1 + 4 * d)) * P :=
      mul_le_mul_of_nonneg_right (additive_power_payment hL) (by linarith)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right Threshold.exchange_additive_payment (Real.rpow_nonneg hL0.le _)) (by linarith)

end

end Erdos287.ClassicalDI.IntervalMean
