import Erdos287.ClassicalDI.SharedShort.Deletion.FixedLoss

namespace Erdos287.ClassicalDI.SharedShort.NativeScales
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem x_one_le {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) : 1 ≤ x :=
  (Deletion.Generic.one_lt_of_M26_quarter_le hx).le

theorem fixed_constant_M0 {x K : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hK : K ≤ (10 : ℝ) ^ (200 : ℕ)) : K ≤ x ^ IntervalMean.v := by
  apply hK.trans
  simpa only [DITail.omega, IntervalMean.v] using
    fixed_large_log_derivative_constant_M26 (Threshold.legacy_quarter_le hx)

theorem b_one {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    1 ≤ x ^ (20 * IntervalMean.v) :=
  Real.one_le_rpow (x_one_le hx) (by norm_num [IntervalMean.v])

theorem fixed_constant_le_b {x K : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hK : K ≤ (10 : ℝ) ^ (200 : ℕ)) : K ≤ x ^ (20 * IntervalMean.v) := by
  exact (fixed_constant_M0 hx hK).trans
    (Real.rpow_le_rpow_of_exponent_le (x_one_le hx) (by norm_num [IntervalMean.v]))

theorem long_le_twice_ideal {x M V I : ℝ} (hM : 0 ≤ M) (hI : 0 < I)
    (hprod : M * V ≤ x) (hIraw : I ≤ 2 * V) : M ≤ 2 * (x / I) := by
  have hh := mul_le_mul_of_nonneg_left hIraw hM
  have hgoal : M * I ≤ 2 * x := by nlinarith only [hh, hprod]
  calc
    M ≤ (2 * x) / I := (le_div_iff₀ hI).mpr hgoal
    _ = 2 * (x / I) := by ring

end
end Erdos287.ClassicalDI.SharedShort.NativeScales
