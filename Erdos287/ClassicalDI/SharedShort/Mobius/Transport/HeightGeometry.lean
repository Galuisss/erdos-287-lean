import Erdos287.ClassicalDI.SharedShort.RegionGeometry
import Erdos287.ClassicalDI.SharedShort.FirstHeight

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open PairPrimeMoment Payment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- The two first heights, after multiplication by the actual Q² factor. -/
theorem height_model_expand {x : ℝ} (hx : 0 < x) (θ ξ ν ρ : ℝ) :
    (x ^ θ) ^ 2 * firstHeightModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x / x ^ ν) =
      x ^ (4 * θ + 2 * ρ + ν - 1) * x ^ (ξ - ρ) +
        x ^ (4 * θ - (ξ - ρ)) * x ^ (ξ - ρ) := by
  have hM : x / x ^ ν = x ^ (1 - ν) := by rw [Real.rpow_sub hx, Real.rpow_one]
  unfold firstHeightModel
  rw [hM, mul_add]
  congr 1
  · calc
      _ = ((x ^ θ) ^ 2 * (x ^ θ) ^ 2 * (x ^ ρ) ^ 2 * x ^ (ξ - ρ)) / x ^ (1 - ν) := by ring
      _ = x ^ (4 * θ + 2 * ρ + ν - 1) * x ^ (ξ - ρ) := by
        simp only [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_sub hx]
        congr 1
        ring
  · simp only [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    congr 1
    ring

/-- Actual Type II margins pay the complete first-height strong support inequality. -/
theorem firstHeight_strong_M0 {x Y θ ξ ν ρ : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hr : TypeIIRegion θ ξ ν ρ)
    (hY : Y ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) *
      firstHeightModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x / x ^ ν)) :
    1000 * (x ^ θ) ^ 2 * Y ≤ x ^ (ξ - ρ) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  obtain ⟨_, _, _, _, _, _, _, _, _, hm2, hm1⟩ := typeII_native_margins hr
  have he1 : 4 * θ + 2 * ρ + ν - 1 ≤ -(1 / 10000 : ℝ) := hm1.trans (by norm_num)
  have he2 : 4 * θ - (ξ - ρ) ≤ -(1 / 10000 : ℝ) := hm2.trans (by norm_num)
  have hs0 : 0 ≤ x ^ (ξ - ρ) := (Real.rpow_pos_of_pos hx0 _).le
  have hc0 : 0 ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) := (Real.rpow_pos_of_pos hx0 _).le
  have hmodel : (x ^ θ) ^ 2 * Y ≤
      2 * x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (-(1 / 10000 : ℝ)) * x ^ (ξ - ρ) := by
    calc
      _ ≤ (x ^ θ) ^ 2 * (x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) *
          firstHeightModel (x ^ θ) (x ^ ρ) (x ^ (ξ - ρ)) (x / x ^ ν)) :=
        mul_le_mul_of_nonneg_left hY (sq_nonneg _)
      _ = x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) *
          (x ^ (4 * θ + 2 * ρ + ν - 1) * x ^ (ξ - ρ) +
            x ^ (4 * θ - (ξ - ρ)) * x ^ (ξ - ρ)) := by
        rw [← height_model_expand hx0 θ ξ ν ρ]
        ring
      _ ≤ x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) *
          (x ^ (-(1 / 10000 : ℝ)) * x ^ (ξ - ρ) + x ^ (-(1 / 10000 : ℝ)) * x ^ (ξ - ρ)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        exact add_le_add
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 he1) hs0)
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 he2) hs0)
      _ = _ := by ring
  have hconst : (2000 : ℝ) ≤ x ^ IntervalMean.v :=
    (by norm_num : (2000 : ℝ) ≤ (10 : ℝ) ^ (200 : ℕ)).trans
      (fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx))
  have hpay : 2000 * x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (-(1 / 10000 : ℝ)) ≤ 1 := by
    calc
      _ ≤ x ^ IntervalMean.v * x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (-(1 / 10000 : ℝ)) := by gcongr
      _ = x ^ (IntervalMean.v + (100 * IntervalMean.d + 50 * IntervalMean.v) - 1 / 10000) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 1 <;> ring
      _ ≤ x ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.v, IntervalMean.d])
      _ = 1 := Real.rpow_zero x
  calc
    _ = 1000 * ((x ^ θ) ^ 2 * Y) := by ring
    _ ≤ 1000 * (2 * x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (-(1 / 10000 : ℝ)) * x ^ (ξ - ρ)) :=
      mul_le_mul_of_nonneg_left hmodel (by norm_num)
    _ = (2000 * x ^ (100 * IntervalMean.d + 50 * IntervalMean.v) * x ^ (-(1 / 10000 : ℝ))) * x ^ (ξ - ρ) := by ring
    _ ≤ 1 * x ^ (ξ - ρ) := mul_le_mul_of_nonneg_right hpay hs0
    _ = _ := one_mul _

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
