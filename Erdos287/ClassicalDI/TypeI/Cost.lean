import Erdos287.ClassicalDI.Payment.M0
import Erdos287.ClassicalDI.TypeI.Transition

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

attribute [local irreducible] M0 sieveDimension Threshold.spectralConstant

def sourceCost (x : ℝ) : ℝ :=
  Threshold.spectralConstant ^ (16 : ℕ) *
    x ^ (128 * Erdos287.PairPrimeMoment.typeISmoothingExponent + 64 * spectralLoss +
      512 * DITail.omega + 32 * Payment.dyadicSlack)

theorem sourceCost_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sourceCost x := by
  exact mul_nonneg (pow_nonneg Threshold.spectralConstant_pos.le 16) (Real.rpow_nonneg hx _)

theorem sourceCost_payment {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    sourceCost x ≤ x ^ (τ / 16) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hsp := pow_le_pow_left₀ Threshold.spectralConstant_pos.le
    (Threshold.spectralConstant_le_tiny_power hx) 16
  unfold sourceCost
  apply (mul_le_mul_of_nonneg_right hsp (by positivity)).trans
  rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  norm_num [τ, spectralLoss, DITail.omega, Payment.dyadicSlack,
    Erdos287.PairPrimeMoment.typeISmoothingExponent]

theorem five_le_margin {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (5 : ℝ) ≤ x ^ (τ / 16) :=
  (by norm_num : (5 : ℝ) ≤ 6).trans (Payment.six_le_sixteenth_power hx)

end
end Erdos287.ClassicalDI.TypeI
