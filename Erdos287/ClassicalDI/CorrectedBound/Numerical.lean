import Erdos287.ClassicalDI.CorrectedBound.SourceFiniteSquare
import Erdos287.ClassicalDI.CorrectedBound.MassAlgebra
import Erdos287.ClassicalDI.Threshold.SpectralConstants
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

theorem add_exp_le_exp_add_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.exp a + Real.exp b ≤ Real.exp (a + b + 1) := by
  have h₁ : Real.exp a ≤ Real.exp (a + b) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp b ≤ Real.exp (a + b) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 2 * Real.exp (a + b) := by linarith
    _ ≤ Real.exp 1 * Real.exp (a + b) :=
      mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem nonnegative_constant_le_exp (a : ℝ) : a ≤ Real.exp a := by
  linarith [Real.add_one_le_exp a]

theorem sourceSquareConstant_le_exp : sourceSquareConstant ≤ Real.exp 1000000000 := by
  have hK : Real.exp 301000 + 100000000 ≤ Real.exp 100301001 :=
    (add_le_add le_rfl (nonnegative_constant_le_exp 100000000)).trans
      (by convert (add_exp_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 301000)
        (by norm_num : (0 : ℝ) ≤ 100000000)) using 1 <;> norm_num)
  have hm : 32 * (Real.exp 200) ^ 2 * (Real.exp 301000 + 100000000) ≤
      Real.exp 100301433 := by
    calc
      _ ≤ Real.exp 32 * (Real.exp 200) ^ 2 * Real.exp 100301001 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (nonnegative_constant_le_exp 32) (sq_nonneg _)) hK
          (by positivity) (by positivity)
      _ = _ := by simp only [pow_two, ← Real.exp_add]; norm_num
  unfold sourceSquareConstant
  exact ((add_le_add (nonnegative_constant_le_exp 20480000) hm).trans
    (by convert (add_exp_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 20480000)
      (by norm_num : (0 : ℝ) ≤ 100301433)) using 1 <;> norm_num)).trans
    (Real.exp_le_exp.mpr (by norm_num))

theorem fullSourceSquareConstant_le_exp : fullSourceSquareConstant ≤ Real.exp 2000000000 := by
  have hpi : Real.pi ^ (4 : ℕ) ≤ 256 := by
    have hh := pow_le_pow_left₀ Real.pi_nonneg Real.pi_le_four 4
    norm_num at hh
    exact hh
  unfold fullSourceSquareConstant
  calc
    _ ≤ 2048 * (Real.exp 1000000) ^ 2 * Real.exp 1000000000 := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (by nlinarith : 8 * Real.pi ^ 4 ≤ 2048) (sq_nonneg _))
        sourceSquareConstant_le_exp sourceSquareConstant_pos.le (by positivity)
    _ ≤ Real.exp 2048 * (Real.exp 1000000) ^ 2 * Real.exp 1000000000 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (nonnegative_constant_le_exp 2048) (sq_nonneg _))
        (Real.exp_pos _).le
    _ = Real.exp 1002002048 := by simp only [pow_two, ← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

theorem averagedMassConstant_le_exp :
    averagedMassConstant ≤ Real.exp 1000000000 * (1 + IntervalMean.averageConstant) := by
  have hc := IntervalMean.averageConstant_pos
  have hm : 16 * Real.exp 301000 + 32 ≤ Real.exp 1000000000 := by
    have hfirst : 16 * Real.exp 301000 ≤ Real.exp 301016 := by
      calc
        _ ≤ Real.exp 16 * Real.exp 301000 :=
          mul_le_mul_of_nonneg_right (nonnegative_constant_le_exp 16) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; norm_num
    exact ((add_le_add hfirst (nonnegative_constant_le_exp 32)).trans
      (by convert (add_exp_le_exp_add_one (by norm_num : (0 : ℝ) ≤ 301016)
        (by norm_num : (0 : ℝ) ≤ 32)) using 1 <;> norm_num)).trans
      (Real.exp_le_exp.mpr (by norm_num))
  have hpoly : averagedMassConstant ≤ (16 * Real.exp 301000 + 32) *
      (1 + IntervalMean.averageConstant) := by
    unfold averagedMassConstant
    nlinarith [Real.exp_pos (301000 : ℝ)]
  exact hpoly.trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem fixed_source_constants_payment :
    fullSourceSquareConstant * averagedMassConstant ≤ Threshold.spectralConstant := by
  have hi : 0 < IntervalMean.initialConstantMajorant := by
    unfold IntervalMean.initialConstantMajorant
    positivity
  have hc := IntervalMean.averageConstant_pos
  have hpow : 1 + IntervalMean.averageConstant ≤
      (1 + IntervalMean.initialConstantMajorant + IntervalMean.averageConstant) ^ (4 : ℕ) := by
    have hsum : 1 ≤ 1 + IntervalMean.initialConstantMajorant + IntervalMean.averageConstant := by linarith
    have hh := pow_le_pow_right₀ hsum (by norm_num : (1 : ℕ) ≤ 4)
    simp only [pow_one] at hh
    linarith
  apply le_trans _ Threshold.spectral_input_constants_payment
  calc
    _ ≤ Real.exp 2000000000 * (Real.exp 1000000000 * (1 + IntervalMean.averageConstant)) :=
      mul_le_mul fullSourceSquareConstant_le_exp averagedMassConstant_le_exp
        averagedMassConstant_pos.le (Real.exp_pos _).le
    _ = Real.exp 3000000000 * (1 + IntervalMean.averageConstant) := by
      rw [← mul_assoc, ← Real.exp_add]
      norm_num
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (by norm_num)) hpow (by positivity) (Real.exp_pos _).le

end

end Erdos287.ClassicalDI.CorrectedBound
