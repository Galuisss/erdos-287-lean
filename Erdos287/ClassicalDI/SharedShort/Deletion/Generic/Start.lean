import Erdos287.ClassicalDI.Threshold.CommonScale
import Erdos287.AffineDivisorMean.B5Absolute

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
open AffineDivisorMean
attribute [local irreducible] sieveDimension M0

theorem pos_of_M26_quarter_le {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) : 0 < x :=
  Threshold.pos_of_quarter_le hx

theorem one_lt_of_M26_quarter_le {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) : 1 < x :=
by
  have hlog := AffineDivisorMean.log_ge_one_e24_of_quarter (Threshold.legacy_quarter_le hx)
  rw [← Real.exp_log (Threshold.pos_of_quarter_le hx)]
  exact Real.one_lt_exp_iff.mpr (by linarith)

theorem log_ge_one_e24_of_quarter {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (1000000000000000000000000 : ℝ) ≤ Real.log x :=
  AffineDivisorMean.log_ge_one_e24_of_quarter (Threshold.legacy_quarter_le hx)

theorem common_scale_bound {x C : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hC : C ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) :
    (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (C + Real.log (2 + Real.log x)) ≤
      (Real.log x) ^ (1 / 1000 : ℝ) := by
  apply Erdos287.common_scale_bound_of_dyadic_lower sieveDimension Threshold.dimension_ge_26 _ hC
  exact Threshold.two_pow_le_log_of_quarter_le (by
    have hh := Threshold.dimension_threshold_exponent_le
    have hp : 0 < sieveDimension ^ 8 := pow_pos sieveDimension_pos _
    omega) hx

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
