module

public import Erdos287.KuznetsovRadial.SameSignMehlerComplex

/-! Uniform genuine Mehler row and angular bounds throughout the native K-order strip. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

lemma norm_mehlerRow_le_cosh_inv (A v : ℝ) : ‖mehlerRow A v‖ ≤ 1 / Real.cosh v := by
  have hr : 0 < Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hg : Real.cosh v ≤ Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.cosh_sq_sub_sinh_sq v, sq_nonneg A])
  rw [mehlerRow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
  exact one_div_le_one_div_of_le (Real.cosh_pos v) hg

lemma norm_exp_div_cosh_le_two {ν : ℂ} (hν : |ν.re| < 1) (u : ℝ) :
    ‖Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ)‖ ≤ 2 := by
  have he : ν.re * u ≤ |u| := by
    calc
      _ ≤ |ν.re * u| := le_abs_self _
      _ = |ν.re| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg u) hν.le
  have hb : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]
      linarith [Real.exp_pos u]
  rw [norm_div, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  exact (div_le_iff₀ (Real.cosh_pos u)).mpr ((Real.exp_le_exp.mpr he).trans hb)

theorem norm_mehlerComplexAngle_le_two {ν : ℂ} (hν : |ν.re| < 1) (A θ : ℝ) :
    ‖mehlerComplexAngle ν A θ‖ ≤ 2 := by
  have he : mehlerComplexAngle ν A θ =
      Complex.exp (ν * (mehlerAngleHeight A θ : ℂ)) / (Real.cosh (mehlerAngleHeight A θ) : ℂ) := by
    simp only [mehlerComplexAngle, mehlerAngleWeight, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [he]
  exact norm_exp_div_cosh_le_two hν _

end

end Erdos287.KuznetsovRadial
