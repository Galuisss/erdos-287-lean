import Erdos287.ClassicalDI.Threshold.IntervalConstants
import Erdos287.ClassicalDI.Threshold.LegacyPayments

/-! The fixed completed spectral constant pays the two interval-average columns. -/

namespace Erdos287.ClassicalDI.Threshold

open ClassicalDI.IntervalMean

attribute [local irreducible] spectralConstant spectralConstantNat

theorem initial_majorant_le_average : initialConstantMajorant ≤ averageConstant := by
  unfold initialConstantMajorant averageConstant
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent, averageExponent])

theorem one_le_averageConstant : 1 ≤ averageConstant := by
  unfold averageConstant
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem spectral_input_constants_payment :
    Real.exp ((10 : ℝ) ^ 25) * (1 + initialConstantMajorant + averageConstant) ^ 4 ≤
      spectralConstant := by
  have hA0 : 0 < initialConstantMajorant := by unfold initialConstantMajorant; positivity
  have hB0 := averageConstant_pos
  have hsum : 1 + initialConstantMajorant + averageConstant ≤ 4 * averageConstant := by
    linarith [initial_majorant_le_average, one_le_averageConstant]
  have hlogsum : Real.log (1 + initialConstantMajorant + averageConstant) ≤
      Real.log 4 + Real.log averageConstant := by
    have h := Real.log_le_log (by positivity : 0 < 1 + initialConstantMajorant + averageConstant) hsum
    rwa [Real.log_mul (by norm_num) hB0.ne'] at h
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbig : (2 : ℝ) * 10 ^ 25 + 16 ≤ (2 : ℝ) ^ averageExponent := by
    exact (by norm_num : (2 : ℝ) * 10 ^ 25 + 16 ≤ 2 ^ 100).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num [averageExponent]))
  have hm := mul_le_mul_of_nonneg_left hlog2lo (by positivity : (0 : ℝ) ≤ 2 ^ averageExponent)
  have hfirst : (10 : ℝ) ^ 25 + 8 * Real.log 2 ≤ (2 : ℝ) ^ averageExponent * Real.log 2 := by
    nlinarith only [hbig, hm, hlog2hi]
  have hcoeff : 5 * (2 : ℝ) ^ averageExponent ≤ (2 : ℝ) ^ (10 ^ 24) := by
    calc
      _ ≤ 8 * (2 : ℝ) ^ averageExponent := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) averageExponent]
      _ = (2 : ℝ) ^ (averageExponent + 3) := by
        rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num [averageExponent])
  apply (Real.log_le_log_iff (by positivity) spectralConstant_pos).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, log_spectralConstant]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [log_averageConstant, hlog4] at hlogsum
  have hlast := mul_le_mul_of_nonneg_right hcoeff (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  norm_num only [Nat.cast_ofNat]
  generalize (2 : ℝ) ^ (10 ^ 24 : ℕ) = P at hlast ⊢
  nlinarith only [hlogsum, hfirst, hlast]

end Erdos287.ClassicalDI.Threshold
