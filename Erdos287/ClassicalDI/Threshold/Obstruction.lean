import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.PrimeScale

/-! Uniform denominator-exclusion payments for every bounded classical CRT template. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount

theorem dimension_threshold_lt_M0 :
    thresholdForDimension ClassicalDI.sieveDimension < ClassicalDI.M0 := by
  have hp := Nat.pow_le_pow_right ClassicalDI.sieveDimension_pos (by decide : 8 ≤ 10)
  have hp0 : 0 < ClassicalDI.sieveDimension ^ 10 := pow_pos ClassicalDI.sieveDimension_pos _
  have he : 1024 * ClassicalDI.sieveDimension ^ 8 < 4096 * ClassicalDI.sieveDimension ^ 10 := by omega
  unfold thresholdForDimension ClassicalDI.M0
  exact pow_lt_pow_right₀ (by decide) (pow_lt_pow_right₀ (by decide) he)

theorem mul_B_lt_M0 {K H : ℕ} (hKH : K ≤ H) (hH : 2 ≤ H)
    (hheight : H ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 8 + 1)) :
    K * Erdos287.B K < ClassicalDI.M0 :=
  (mul_B_le_thresholdForDimension dimension_ge_26 hKH hH hheight).trans_lt dimension_threshold_lt_M0

theorem ten_thousand_mul_height_lt_M0 {H : ℕ}
    (hheight : H ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 8 + 1)) :
    10000 * H < ClassicalDI.M0 :=
  (ten_thousand_mul_height_le_thresholdForDimension dimension_ge_26 hheight).trans_lt
    dimension_threshold_lt_M0

theorem maximum_gt_obstruction {M K H : ℕ} (hM : ClassicalDI.M0 ≤ M)
    (hKH : K ≤ H) (hH : 2 ≤ H)
    (hheight : H ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 8 + 1)) :
    K * Erdos287.B K < M ∧ 10000 * H < M :=
  ⟨(mul_B_lt_M0 hKH hH hheight).trans_le hM,
    (ten_thousand_mul_height_lt_M0 hheight).trans_le hM⟩

theorem prime_exclusion_budget {M K H p : ℕ} (hM : ClassicalDI.M0 ≤ M)
    (hKH : K ≤ H) (hH : 2 ≤ H)
    (hheight : H ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 8 + 1))
    (hscale : M < K * p) : Erdos287.B (M / p) < p :=
  obstruction_quotient_lt_of_scale ((mul_B_lt_M0 hKH hH hheight).le.trans hM) hscale

end Erdos287.ClassicalDI.Threshold
