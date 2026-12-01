import Erdos287.ClassicalDI.SharedShort.RootPayment
import Erdos287.ClassicalDI.SharedShort.Deletion.InnerCutoffs
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusCeilBudget

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment Payment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem mobius_cutoff_count_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    ((⌈Deletion.shortGcdCutoff x⌉₊ * ⌈Deletion.shortGcdCutoff x⌉₊ : ℕ) : ℝ) ≤ x ^ IntervalMean.v := by
  have hp := sharedShort_ceil_cutoff_power_M26 (Threshold.legacy_quarter_le hx) 1 2 (by norm_num) (by norm_num)
  simpa only [Deletion.shortGcdCutoff, pow_one, pow_two, Nat.cast_mul, IntervalMean.v] using hp

theorem cutoff_first_tail_le_one_M0 {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) :
    2 * x ^ IntervalMean.v * N ^ (-77 : ℝ) ≤ 1 := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx0 := hN0.trans_le hNx
  have hN2 : 2 ≤ N := by
    calc
      (2 : ℝ) ≤ 6 := by norm_num
      _ ≤ N ^ (τ / 16) := six_le_sixteenth_power hN
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [τ])
      _ = N := Real.rpow_one N
  have hscale : x ^ IntervalMean.v ≤ N := by
    apply (Real.rpow_le_rpow hx0.le hxN (by norm_num [IntervalMean.v])).trans
    rw [← Real.rpow_mul hN0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num [IntervalMean.v] : (1 + 2 * IntervalMean.v) * IntervalMean.v ≤ 1)).trans_eq (Real.rpow_one N)
  have hmul : N * N ^ (-77 : ℝ) = N ^ (-76 : ℝ) := by
    calc
      _ = N ^ (1 : ℝ) * N ^ (-77 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  calc
    _ ≤ 2 * N * N ^ (-77 : ℝ) := by gcongr
    _ = 2 * N ^ (-76 : ℝ) := by rw [mul_assoc, hmul]
    _ ≤ 2 * N ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (-76 : ℝ) ≤ -1)) (by norm_num)
    _ = 2 / N := by rw [Real.rpow_neg_one]; rfl
    _ ≤ 1 := (div_le_one hN0).mpr hN2

/-- The original sharp Fourier tail fits in the reserved half of the retained power budget. -/
theorem cutoff_first_tail_half_reference_M0 {N x S V : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v)) (hS : 0 < S) (hSV : S ≤ V) :
    2 * ((⌈Deletion.shortGcdCutoff x⌉₊ * ⌈Deletion.shortGcdCutoff x⌉₊ : ℕ) : ℝ) * N ^ (-77 : ℝ) ≤
      ((x * V / S) * x ^ (-(τ / 4))) / 2 := by
  have hx := hN.trans hNx
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hscale : x ≤ x * V / S := by
    apply (le_div_iff₀ hS).mpr
    exact mul_le_mul_of_nonneg_left hSV hx0.le
  have hpower : x ^ (τ / 16) ≤ x * x ^ (-(τ / 4)) := by
    calc
      _ ≤ x ^ (1 - τ / 4) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [τ])
      _ = x * x ^ (-(τ / 4)) := by rw [show 1 - τ / 4 = 1 + -(τ / 4) by ring, Real.rpow_add hx0, Real.rpow_one]
  have href : 6 ≤ (x * V / S) * x ^ (-(τ / 4)) :=
    ((six_le_sixteenth_power hx).trans hpower).trans
      (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hx0.le _))
  calc
    _ ≤ 2 * x ^ IntervalMean.v * N ^ (-77 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mobius_cutoff_count_M0 hx) (by norm_num))
        (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)
    _ ≤ 1 := cutoff_first_tail_le_one_M0 hN hNx hxN
    _ ≤ _ := by linarith only [href]

end
end Erdos287.ClassicalDI.SharedShort
