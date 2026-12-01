import Erdos287.ClassicalDI.SharedShort.RootBoxScalar
import Erdos287.ClassicalDI.Payment.M0

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open Payment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The original three-term source and both physical heights pay the retained row. -/
theorem rootBox_typeII_payment {x θ ξ ν ρ M K H b c z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hregion : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hbX : b ≤ x ^ (20 * IntervalMean.v))
    (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hmodel : z ^ 2 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 11 *
      typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H) :
    z ≤ (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans (Real.log_le_self hx0.le)
  apply typeII_from_cauchy hx1 hregion hM hMV hK
    (Real.sqrt_nonneg (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 11)) hc hz hH
  · simpa only [Real.sq_sqrt (by positivity : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 11)]
      using hmodel
  · exact (rootBox_cost_eleven_le_total hx hb hc hbX hcX).trans (raw_cost_le_sixteenth_margin hx)
  · exact six_le_sixteenth_power hx

theorem rootBox_typeII_fourteen_payment {x θ ξ ν ρ M K H b c z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hregion : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hbX : b ≤ x ^ (20 * IntervalMean.v))
    (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hmodel : z ^ 2 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14 *
      typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H) :
    z ≤ (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans (Real.log_le_self hx0.le)
  apply typeII_from_cauchy hx1 hregion hM hMV hK
    (Real.sqrt_nonneg (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14)) hc hz hH
  · simpa only [Real.sq_sqrt (by positivity : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14)]
      using hmodel
  · exact (rootBox_cost_fourteen_le_total hx hb hc hbX hcX).trans (raw_cost_le_sixteenth_margin hx)
  · exact six_le_sixteenth_power hx

/-- The finite root-cell sum is included in the actual classical Type II payment. -/
theorem rootBox_typeII_aggregate_payment {x θ ξ ν ρ M K H b c T z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hregion : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hbX : b ≤ x ^ (20 * IntervalMean.v))
    (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hTX : T ≤ x ^ (200 * IntervalMean.v))
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hmodel : z ^ 2 ≤ T ^ 2 * (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) *
      typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H) :
    z ≤ (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hCsp := Threshold.spectralConstant_pos
  have hF0 : 0 ≤ Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14 := by positivity
  have hx1 : 1 ≤ x := (Threshold.one_le_log_of_quarter_le hx).trans (Real.log_le_self hx0.le)
  apply typeII_from_cauchy hx1 hregion hM hMV hK
    (show 0 ≤ T * Real.sqrt (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) by positivity) hc hz hH
  · simpa only [mul_pow, Real.sq_sqrt hF0] using hmodel
  · exact (rootBox_aggregate_cost_le_total hx hb hc hT hbX hcX hTX).trans (raw_cost_le_sixteenth_margin hx)
  · exact six_le_sixteenth_power hx

/-- The actual HB short length is used in the final relative source bound. -/
theorem rootBox_typeII_raw_payment {x θ ξ ν ρ M K H b c T Vraw z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hregion : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hbX : b ≤ x ^ (20 * IntervalMean.v))
    (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hTX : T ≤ x ^ (100 * IntervalMean.v)) (hVraw : x ^ ν ≤ 2 * Vraw)
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hmodel : z ^ 2 ≤ T ^ 2 * (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) *
      typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H) :
    z ≤ (x * Vraw / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have htwo : (2 : ℝ) ≤ x ^ IntervalMean.v := by
    have hp := PairPrimeMoment.regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (J := 1) (by norm_num)
    rw [pow_one] at hp
    have hl := Threshold.one_le_log_of_quarter_le hx
    exact (show (2 : ℝ) ≤ 100 * Real.log x by linarith).trans hp
  have hT2 : 2 * T ≤ x ^ (200 * IntervalMean.v) := by
    calc
      _ ≤ x ^ IntervalMean.v * x ^ (100 * IntervalMean.v) := mul_le_mul htwo hTX hT (by positivity)
      _ = x ^ (101 * IntervalMean.v) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.v])
  have hmodel2 : (2 * z) ^ 2 ≤ (2 * T) ^ 2 *
      (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) *
        typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H := by
    have hh := mul_le_mul_of_nonneg_left hmodel (by norm_num : (0 : ℝ) ≤ 4)
    convert hh using 1 <;> ring
  have hp := rootBox_typeII_aggregate_payment hx hregion hM hMV hK hb hc
    (show 0 ≤ 2 * T by positivity) (show 0 ≤ 2 * z by positivity) hbX hcX hT2 hH hmodel2
  have hscale : (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) ≤
      2 * ((x * Vraw / x ^ (ξ - ρ)) * x ^ (-(τ / 4))) := by
    have hh := mul_le_mul_of_nonneg_left hVraw
      (show 0 ≤ x / x ^ (ξ - ρ) * x ^ (-(τ / 4)) by positivity)
    convert hh using 1 <;> ring
  linarith only [hp, hscale]

theorem rootBox_typeII_raw_half_payment {x θ ξ ν ρ M K H b c T Vraw z : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hregion : TypeIIRegion θ ξ ν ρ)
    (hM : 0 < M) (hMV : M * x ^ ν = x) (hK : K = x ^ ν / x ^ (ξ - ρ))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hbX : b ≤ x ^ (20 * IntervalMean.v))
    (hcX : c ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v))
    (hTX : T ≤ x ^ (100 * IntervalMean.v)) (hVraw : x ^ ν ≤ 2 * Vraw)
    (hH : H ≤ c * ((x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ) / M + (x ^ θ) ^ 2))
    (hmodel : z ^ 2 ≤ T ^ 2 * (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) *
      typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H) :
    2 * z ≤ (x * Vraw / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have htwo : (4 : ℝ) ≤ x ^ IntervalMean.v := by
    have hp := PairPrimeMoment.regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (J := 1) (by norm_num)
    rw [pow_one] at hp
    have hl := Threshold.one_le_log_of_quarter_le hx
    exact (show (4 : ℝ) ≤ 100 * Real.log x by linarith).trans hp
  have hT2 : 4 * T ≤ x ^ (200 * IntervalMean.v) := by
    calc
      _ ≤ x ^ IntervalMean.v * x ^ (100 * IntervalMean.v) := mul_le_mul htwo hTX hT (by positivity)
      _ = x ^ (101 * IntervalMean.v) := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.v])
  have hmodel2 : (4 * z) ^ 2 ≤ (4 * T) ^ 2 *
      (Threshold.spectralConstant * x ^ rootBoxPowerLoss * b ^ 14) *
        typeIIModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x ^ ν) M K x H := by
    have hh := mul_le_mul_of_nonneg_left hmodel (by norm_num : (0 : ℝ) ≤ 16)
    convert hh using 1 <;> ring
  have hp := rootBox_typeII_aggregate_payment hx hregion hM hMV hK hb hc
    (show 0 ≤ 4 * T by positivity) (show 0 ≤ 4 * z by positivity) hbX hcX hT2 hH hmodel2
  have hscale : (x * x ^ ν / x ^ (ξ - ρ)) * x ^ (-(τ / 4)) ≤
      2 * ((x * Vraw / x ^ (ξ - ρ)) * x ^ (-(τ / 4))) := by
    have hh := mul_le_mul_of_nonneg_left hVraw
      (show 0 ≤ x / x ^ (ξ - ρ) * x ^ (-(τ / 4)) by positivity)
    convert hh using 1 <;> ring
  linarith only [hp, hscale]

end
end Erdos287.ClassicalDI.SharedShort
