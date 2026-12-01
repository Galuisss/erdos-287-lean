import Erdos287.ClassicalDI.Threshold.CommonScale
import Erdos287.ScaleTransfer

/-! All endpoint and retained-box scales inherit the closed classical starting point. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount

theorem modulus_le_sqrt {M D : ℝ} (hM : (ClassicalDI.M0 : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 10)) : D ≤ Real.sqrt M := by
  have hthreshold : (thresholdForDimension ClassicalDI.sieveDimension : ℝ) ≤ ClassicalDI.M0 := by
    exact_mod_cast dimension_threshold_le_M0
  apply modulus_le_sqrt_of_dimension_threshold ClassicalDI.sieveDimension dimension_ge_26 _ hD hDbound
  exact hthreshold.trans hM

theorem scale_bounds {M D S : ℝ} (hM : (ClassicalDI.M0 : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 10)) (hS : 1 ≤ S) :
    Real.sqrt M ≤ S * M / D ∧ (ClassicalDI.M0 : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt M := by
  have hthreshold : (thresholdForDimension ClassicalDI.sieveDimension : ℝ) ≤ ClassicalDI.M0 := by
    exact_mod_cast dimension_threshold_le_M0
  constructor
  · exact (scale_bounds_of_dimension_threshold ClassicalDI.sieveDimension dimension_ge_26
      (hthreshold.trans hM) hD hDbound hS).1
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow M0_cast_pos.le hM (by norm_num)

theorem quarter_le_sqrt_of_half_le {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 2 : ℝ) ≤ x) :
    (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (ClassicalDI.M0 : ℝ) ^ (1 / 2 : ℝ))
    hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul M0_cast_pos.le, ← Real.sqrt_eq_rpow x] at h
  norm_num at h
  exact h

theorem shortened_scale_above_quarter {M D S x x' : ℝ}
    (hM : (ClassicalDI.M0 : ℝ) ≤ M) (hD : 0 < D)
    (hDbound : D ≤ (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ 10)) (hS : 1 ≤ S)
    (hx : S * M / D ≤ x)
    (hx' : x * Real.exp (-2 * (Real.log x) ^ (1 / 50 : ℝ)) ≤ x') :
    (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x ∧
      Real.sqrt x ≤ x' ∧ (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x' := by
  obtain ⟨hscale, hhalf⟩ := scale_bounds hM hD hDbound hS
  have hxhalf : (ClassicalDI.M0 : ℝ) ^ (1 / 2 : ℝ) ≤ x := hhalf.trans (hscale.trans hx)
  have hbase : (1 : ℝ) ≤ ClassicalDI.M0 := by exact_mod_cast one_lt_M0.le
  have hquarter : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans hxhalf
  have hlog : 16 ≤ Real.log x := by
    have h := Erdos287.two_pow_le_log_of_M26_quarter_le (e := 4)
      (by have := Erdos287.threshold_exponent_ge_1024; omega) (legacy_quarter_le hquarter)
    norm_num at h
    exact h
  have hsqrt : Real.sqrt x ≤ x' :=
    (Erdos287.sqrt_le_shortened_scale (pos_of_quarter_le hquarter) hlog).trans hx'
  exact ⟨hquarter, hsqrt, (quarter_le_sqrt_of_half_le hxhalf).trans hsqrt⟩

theorem prime_endpoint_bounds {N D A c : ℝ} (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hA : 1 ≤ A) (hAD : A ≤ D) (hc : 1 ≤ c) (hc' : c ≤ 39) :
    N ≤ 1 + c * A * N ∧ 1 + c * A * N ≤ 40 * D * N := by
  have hAN : 1 ≤ c * A := one_le_mul_of_one_le_of_one_le hc hA
  have hlo := mul_le_mul_of_nonneg_right hAN (by linarith : 0 ≤ N)
  have hca : c * A ≤ 39 * D := mul_le_mul hc' hAD (by linarith) (by norm_num)
  have hhi := mul_le_mul_of_nonneg_right hca (by linarith : 0 ≤ N)
  have hDN : 1 ≤ D * N := one_le_mul_of_one_le_of_one_le hD hN
  constructor <;> nlinarith

end Erdos287.ClassicalDI.Threshold
