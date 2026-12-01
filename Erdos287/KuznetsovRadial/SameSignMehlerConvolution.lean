module

public import Erdos287.KuznetsovRadial.SameSignAngularRational
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The exact elementary sech convolution underlying the native Mehler spectral bridge. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

lemma cosh_sub_inverse_product (v u : ℝ) :
    (1 / Real.cosh (v - u)) * (1 / Real.cosh u) =
      Real.cosh v / ((Real.cosh v) ^ 2 + (Real.sinh u) ^ 2) +
        (Real.sinh v * Real.sinh u) /
          (Real.cosh u * ((Real.cosh v) ^ 2 + (Real.sinh u) ^ 2)) := by
  have hi : (Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u) *
      (Real.cosh v * Real.cosh u + Real.sinh v * Real.sinh u) =
        (Real.cosh v) ^ 2 + (Real.sinh u) ^ 2 := by
    calc
      _ = (Real.cosh v) ^ 2 * ((Real.cosh u) ^ 2 - (Real.sinh u) ^ 2) +
          ((Real.cosh v) ^ 2 - (Real.sinh v) ^ 2) * (Real.sinh u) ^ 2 := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, Real.cosh_sq_sub_sinh_sq]; ring
  have hden : Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u ≠ 0 := by
    rw [← Real.cosh_sub]
    exact (Real.cosh_pos _).ne'
  have hq : (Real.cosh v) ^ 2 + (Real.sinh u) ^ 2 ≠ 0 := by positivity
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hh : 1 / (Real.cosh v * Real.cosh u - Real.sinh v * Real.sinh u) =
      (Real.cosh v * Real.cosh u + Real.sinh v * Real.sinh u) /
        ((Real.cosh v) ^ 2 + (Real.sinh u) ^ 2) := by
    apply (eq_div_iff hq).mpr
    rw [← hi]
    field_simp
  rw [Real.cosh_sub, hh]
  field_simp
  <;> ring

def mehlerAngleHeight (A θ : ℝ) : ℝ := Real.arsinh (A * Real.cos θ)

def mehlerAngleWeight (A θ : ℝ) : ℝ := 1 / Real.cosh (mehlerAngleHeight A θ)

def mehlerOddAngle (v A θ : ℝ) : ℝ :=
  (Real.sinh v * (A * Real.cos θ)) /
    (Real.sqrt (1 + (A * Real.cos θ) ^ 2) * ((Real.cosh v) ^ 2 + (A * Real.cos θ) ^ 2))

lemma mehlerAngle_kernel_eq (v A θ : ℝ) :
    (1 / Real.cosh (v - mehlerAngleHeight A θ)) * mehlerAngleWeight A θ =
      Real.cosh v / ((Real.cosh v) ^ 2 + A ^ 2 * (Real.cos θ) ^ 2) + mehlerOddAngle v A θ := by
  rw [mehlerAngleWeight, cosh_sub_inverse_product]
  simp only [mehlerAngleHeight, Real.sinh_arsinh, Real.cosh_arsinh, mehlerOddAngle, mul_pow]

lemma integral_mehlerOddAngle (v A : ℝ) : (∫ θ : ℝ in 0..Real.pi, mehlerOddAngle v A θ) = 0 := by
  have he (θ : ℝ) : mehlerOddAngle v A (Real.pi - θ) = -mehlerOddAngle v A θ := by
    simp only [mehlerOddAngle, Real.cos_pi_sub, mul_neg, neg_sq, mul_neg, neg_div]
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
    (mehlerOddAngle v A) Real.pi
  simp_rw [he] at hh
  rw [intervalIntegral.integral_neg] at hh
  simp only [sub_self, sub_zero] at hh
  linear_combination -hh / 2

lemma continuous_mehlerAngleHeight (A : ℝ) : Continuous (mehlerAngleHeight A) := by
  unfold mehlerAngleHeight
  exact Real.continuous_arsinh.comp
    ((continuous_const : Continuous (fun _ : ℝ => A)).mul Real.continuous_cos)

lemma continuous_mehlerAngleWeight (A : ℝ) : Continuous (mehlerAngleWeight A) :=
  continuous_const.div (Real.continuous_cosh.comp (continuous_mehlerAngleHeight A))
    (fun θ => (Real.cosh_pos _).ne')

lemma continuous_mehlerOddAngle (v A : ℝ) : Continuous (mehlerOddAngle v A) := by
  unfold mehlerOddAngle
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro θ
  have hs : 0 < Real.sqrt (1 + (A * Real.cos θ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < (Real.cosh v) ^ 2 + (A * Real.cos θ) ^ 2 := by positivity
  exact (mul_pos hs hc).ne'

/-- Exact positive angular convolution: the Mehler row is a genuine sech average. -/
theorem integral_mehlerAngle_sech (v A : ℝ) :
    (∫ θ : ℝ in 0..Real.pi,
      (1 / Real.cosh (v - mehlerAngleHeight A θ)) * mehlerAngleWeight A θ) =
        Real.pi / Real.sqrt (1 + A ^ 2 + (Real.sinh v) ^ 2) := by
  simp_rw [mehlerAngle_kernel_eq]
  have hc : Continuous (fun θ : ℝ =>
      Real.cosh v / ((Real.cosh v) ^ 2 + A ^ 2 * (Real.cos θ) ^ 2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro θ
    have hh : 0 < (Real.cosh v) ^ 2 + A ^ 2 * (Real.cos θ) ^ 2 := by positivity
    exact hh.ne'
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((continuous_mehlerOddAngle v A).intervalIntegrable _ _), integral_mehlerOddAngle,
    add_zero, integral_angular_laplace_cos (Real.cosh_pos v) A]
  congr 2
  nlinarith only [Real.cosh_sq_sub_sinh_sq v]

end

end Erdos287.KuznetsovRadial
