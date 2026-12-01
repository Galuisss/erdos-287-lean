import Erdos287.ClassicalDI.Threshold.Cost
import Erdos287.ClassicalDI.Threshold.LegacyPayments
import Erdos287.ClassicalDI.IntervalMean.Constants

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
attribute [local irreducible] sieveDimension M0 blockSize groupCount

/-- The common raw power allowance for the complete classical shared-short calculation. -/
def totalPowerLoss : ℝ := 1000 * IntervalMean.d + 150 * IntervalMean.v

theorem raw_cost_le_sixteenth_margin {x : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    Threshold.spectralConstant * x ^ totalPowerLoss ≤ x ^ (τ / 16) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans (Real.log_le_self hx0.le)
  calc
    _ ≤ x ^ (1 / (10 : ℝ) ^ 12) * x ^ totalPowerLoss :=
      mul_le_mul_of_nonneg_right (Threshold.spectralConstant_le_tiny_power hx) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 / (10 : ℝ) ^ 12 + totalPowerLoss) := (Real.rpow_add hx0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num [totalPowerLoss, IntervalMean.d, IntervalMean.v, τ])

theorem physical_cost_le {x b : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hb : 0 ≤ b)
    (hbX : b ≤ x ^ (4 * IntervalMean.v)) :
    Real.sqrt (5 * Threshold.spectralConstant * x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) * b ^ 6) ≤
      Threshold.spectralConstant * x ^ (15 * IntervalMean.d + 22 * IntervalMean.v) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hC0 := Threshold.spectralConstant_pos
  have hC5 : 5 ≤ Threshold.spectralConstant :=
    (by norm_num : (5 : ℝ) ≤ 10 ^ (1 : ℕ)).trans
      (Threshold.ten_pow_le_spectralConstant (by norm_num : (1 : ℕ) ≤ 10 ^ 23))
  have hb6 : b ^ 6 ≤ x ^ (24 * IntervalMean.v) := by
    apply (pow_le_pow_left₀ hb hbX 6).trans_eq
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  have hs : 5 * Threshold.spectralConstant ≤ Threshold.spectralConstant ^ 2 := by nlinarith
  apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ Threshold.spectralConstant ^ 2 * x ^ (30 * IntervalMean.d + 20 * IntervalMean.v) *
        x ^ (24 * IntervalMean.v) := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le, mul_assoc, ← Real.rpow_add hx0]
      congr 1
      ring

end
end Erdos287.ClassicalDI.SharedShort
