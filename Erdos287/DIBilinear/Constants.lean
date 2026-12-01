module

public import Erdos287.DIBilinear.FixedGain

/-! One explicit constant for all complete fixed-gain native blocks. -/

@[expose] public section

namespace Erdos287.DIBilinear

lemma di_constant_bound :
    8 * (400 + 2 * Real.exp 200 * (Real.exp 301000 + 100000000)) ≤ Real.exp 304000 := by
  have h0 : (150501 : ℝ) ≤ Real.exp 150500 := by linarith [Real.add_one_le_exp (150500 : ℝ)]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 150501) h0 2
  have heq : Real.exp (150500 : ℝ) ^ 2 = Real.exp 301000 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [heq] at hs
  have hE : (100000000 : ℝ) ≤ Real.exp 301000 := by norm_num at hs; linarith
  have hA : (400 : ℝ) ≤ Real.exp 301200 := by linarith [Real.add_one_le_exp (301200 : ℝ)]
  have hB : (40 : ℝ) ≤ Real.exp 2800 := by linarith [Real.add_one_le_exp (2800 : ℝ)]
  have hc : 2 * Real.exp 200 * (Real.exp 301000 + 100000000) ≤ 4 * Real.exp 301200 := by
    have hh := mul_le_mul_of_nonneg_left (show Real.exp 301000 + 100000000 ≤ 2 * Real.exp 301000 by linarith)
      (show 0 ≤ 2 * Real.exp 200 by positivity)
    rw [show Real.exp 301200 = Real.exp 200 * Real.exp 301000 by rw [← Real.exp_add]; norm_num]
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hB (Real.exp_pos 301200).le
  rw [← Real.exp_add] at hh
  norm_num at hh
  linarith

theorem di_envelope_bound {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) :
    8 * (400 * d + 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
      (Real.exp 301000 + 100000000)) ≤ Real.exp 304000 * (1 + Real.log (2 * Y)) * d := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hHd : 0 ≤ (1 + Real.log (2 * Y)) * d := by positivity
  have hh := mul_le_mul_of_nonneg_right di_constant_bound hHd
  have hbase : 400 * d ≤ 400 * ((1 + Real.log (2 * Y)) * d) := by
    nlinarith [mul_nonneg hlog hd]
  nlinarith

end Erdos287.DIBilinear
