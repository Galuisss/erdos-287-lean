import Erdos287.ClassicalDI.Threshold.ErrorPowers

/-! Uniform payments for concrete finite masses and their polylogarithmic factors. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount

theorem cost_le_tiny_power {x A : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hA : 0 < A)
    (hlog : Real.log A ≤ (Real.log x) ^ (1 / 1000 : ℝ)) :
    A ≤ x ^ (1 / (10 : ℝ) ^ 12) := by
  apply Real.le_rpow_of_log_le (pos_of_quarter_le hx)
  exact hlog.trans (small_power_le_tiny_linear (log_ge_two_pow_thousand hx))

theorem tiny_power_le_sixteenth_margin {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    x ^ (1 / (10 : ℝ) ^ 12) ≤ x ^ (ClassicalDI.τ / 16) := by
  have hx1 : 1 ≤ x := (one_le_log_of_quarter_le hx).trans (Real.log_le_self (pos_of_quarter_le hx).le)
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [ClassicalDI.τ])

theorem cost_le_sixteenth_margin {x A : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hA : 0 < A)
    (hlog : Real.log A ≤ (Real.log x) ^ (1 / 1000 : ℝ)) :
    A ≤ x ^ (ClassicalDI.τ / 16) :=
  (cost_le_tiny_power hx hA hlog).trans (tiny_power_le_sixteenth_margin hx)

theorem fixed_polylog_cost_le_tiny_power {x A : ℝ} {p : ℕ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hA : 1 ≤ A)
    (hlog : Real.log A ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6))
    (hp : p ≤ 2 ^ (ClassicalDI.sieveDimension ^ 8 + 4)) :
    A * (2 + Real.log x) ^ p ≤ x ^ (1 / (10 : ℝ) ^ 12) := by
  have hA0 : 0 < A := by linarith
  have hv := one_le_log_of_quarter_le hx
  have hbase : 0 < 2 + Real.log x := by linarith
  have hL : 0 ≤ Real.log (2 + Real.log x) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ Real.log A := Real.log_nonneg hA
  have hcoeff : (1 : ℝ) ≤ (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) :=
    one_le_pow₀ (by norm_num)
  have hp' : (p : ℝ) ≤ (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 8 + 4) := by exact_mod_cast hp
  have hm₁ := mul_le_mul_of_nonneg_right hcoeff hC
  have hm₂ := mul_le_mul_of_nonneg_right hp' hL
  have hcommon := common_scale_bound hx hC
    (hlog.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  apply cost_le_tiny_power hx (mul_pos hA0 (pow_pos hbase _))
  rw [Real.log_mul hA0.ne' (pow_ne_zero _ hbase.ne'), Real.log_pow]
  nlinarith only [hm₁, hm₂, hcommon]

theorem fixed_polylog_cost_le_sixteenth_margin {x A : ℝ} {p : ℕ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hA : 1 ≤ A)
    (hlog : Real.log A ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6))
    (hp : p ≤ 2 ^ (ClassicalDI.sieveDimension ^ 8 + 4)) :
    A * (2 + Real.log x) ^ p ≤ x ^ (ClassicalDI.τ / 16) :=
  (fixed_polylog_cost_le_tiny_power hx hA hlog hp).trans (tiny_power_le_sixteenth_margin hx)

end Erdos287.ClassicalDI.Threshold
