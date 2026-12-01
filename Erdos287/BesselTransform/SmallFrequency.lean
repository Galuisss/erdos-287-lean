import Erdos287.BesselTransform.ComplexOrder
import Erdos287.BesselTransform.LargeFrequency
import Erdos287.BesselTransform.Exceptional

/-! Removal of the small real-frequency DI denominator by actual order differentiation. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

def smallOrderStrip : Set ℂ := {z | z.re = 0 ∧ -2 ≤ z.im ∧ z.im ≤ 2}

lemma convex_smallOrderStrip : Convex ℝ smallOrderStrip :=
  (convex_hyperplane Complex.reLm.isLinear (0 : ℝ)).inter
    ((convex_halfSpace_ge Complex.imLm.isLinear (-2 : ℝ)).inter
      (convex_halfSpace_le Complex.imLm.isLinear (2 : ℝ)))

lemma norm_besselJ_imag_difference_le {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (ht : |t| ≤ 1) :
    ‖Complex.besselJ (((2 * t : ℝ) : ℂ) * Complex.I) x -
      Complex.besselJ (((-2 * t : ℝ) : ℂ) * Complex.I) x‖ ≤
      4 * |t| * Real.exp 20 * (Real.log (2 / x) + 1) := by
  have hminus : (((-2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have hplus : (((2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℂ ↦ Complex.besselJ z x)
    (C := Real.exp 20 * (Real.log (2 / x) + 1)) (s := smallOrderStrip)
    (fun z hz ↦ (hasDerivAt_native_besselJ_order hx hx' hz.1).differentiableAt)
    (fun z hz ↦ by
      rw [(hasDerivAt_native_besselJ_order hx hx' hz.1).deriv]
      exact norm_orderJDeriv_le hx hx' hz.1 (abs_le.mpr hz.2))
    convex_smallOrderStrip hminus hplus
  have he : (((2 * t : ℝ) : ℂ) * Complex.I) - (((-2 * t : ℝ) : ℂ) * Complex.I) =
      (4 : ℂ) * (t : ℂ) * Complex.I := by push_cast; ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at h
  nlinarith

lemma norm_diCoefficient (t : ℝ) :
    ‖diCoefficient t‖ = Real.pi / (2 * Real.sinh (Real.pi * |t|)) := by
  have hs : ‖Complex.sinh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.sinh (Real.pi * |t|) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  rw [diCoefficient, norm_div, norm_mul, norm_mul, hs]
  norm_num only [Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

lemma norm_diCoefficient_mul_frequency_le_half {t : ℝ} (ht : t ≠ 0) :
    ‖diCoefficient t‖ * |t| ≤ 1 / 2 := by
  have htp : 0 < |t| := abs_pos.mpr ht
  have hs : 0 < Real.sinh (Real.pi * |t|) := Real.sinh_pos_iff.mpr (by positivity)
  have hlo : Real.pi * |t| ≤ Real.sinh (Real.pi * |t|) := Real.self_le_sinh_iff.mpr (by positivity)
  rw [norm_diCoefficient, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sinh (Real.pi * |t|))).mpr
  nlinarith

lemma sameSignKernel_eq_diCoefficient (t x : ℝ) (ht : t ≠ 0) :
    sameSignKernel t x = diCoefficient t *
      (Complex.besselJ (2 * Complex.I * (t : ℂ)) x - Complex.besselJ (-2 * Complex.I * (t : ℂ)) x) := by
  unfold sameSignKernel diCoefficient
  rw [ite_eq_right (show (t : ℂ) ≠ 0 by exact_mod_cast ht)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The difference of true imaginary-order functions removes the small `sinh(πt)` denominator. -/
theorem norm_sameSignKernel_smallFrequency_le {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (ht : |t| ≤ 1) :
    ‖sameSignKernel t x‖ ≤ 2 * Real.exp 20 * (Real.log (2 / x) + 1) := by
  have hL : 0 ≤ Real.log (2 / x) := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  by_cases ht0 : t = 0
  · subst t
    simp only [sameSignKernel, Complex.ofReal_zero, ite_true, norm_mul]
    norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hd := norm_orderJDeriv_le hx hx' (z := 0) (by simp) (by simp)
    rw [← (hasDerivAt_native_besselJ_order hx hx' (z := 0) (by simp)).deriv] at hd
    calc
      _ ≤ 2 * (Real.exp 20 * (Real.log (2 / x) + 1)) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by ring
  have hJ := norm_besselJ_imag_difference_le hx hx' ht
  have hord₁ : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hord₂ : -2 * Complex.I * (t : ℂ) = ((-2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [sameSignKernel_eq_diCoefficient t x ht0, hord₁, hord₂, norm_mul]
  calc
    _ ≤ ‖diCoefficient t‖ * (4 * |t| * Real.exp 20 * (Real.log (2 / x) + 1)) :=
      mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
    _ = 4 * (‖diCoefficient t‖ * |t|) * Real.exp 20 * (Real.log (2 / x) + 1) := by ring
    _ ≤ _ := by
      have hcoef := norm_diCoefficient_mul_frequency_le_half ht0
      have h := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ Real.exp 20 * (Real.log (2 / x) + 1) by positivity)
      nlinarith

lemma smallFrequency_numeric_constant : (352 : ℝ) * Real.exp 20 ≤ Real.exp 200 := by
  have he : (352 : ℝ) ≤ Real.exp 180 := by
    have h := Real.add_one_le_exp (90 : ℝ)
    rw [show (180 : ℝ) = 90 + 90 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 180 * Real.exp 20 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

lemma norm_sameSignKernel_smallFrequency_support_le {x Y t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (ht : |t| ≤ 1) :
    ‖sameSignKernel t x‖ ≤ Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 1 ≤ 11 * (1 + Real.log (2 * Y)) := by linarith
  have hK := norm_sameSignKernel_smallFrequency_le hx hx' ht
  have hK' : ‖sameSignKernel t x‖ ≤ 22 * Real.exp 20 * (1 + Real.log (2 * Y)) := by
    have hm := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2 * Real.exp 20 by positivity)
    nlinarith
  have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
    convert pow_le_pow_left₀ (show 0 ≤ 1 + |t| by positivity) (show 1 + |t| ≤ 2 by linarith) 4 using 1 <;> norm_num
  apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
  have hprod := mul_le_mul hK' hden (by positivity) (show 0 ≤ 22 * Real.exp 20 * (1 + Real.log (2 * Y)) by positivity)
  have hc := mul_le_mul_of_nonneg_right smallFrequency_numeric_constant (show 0 ≤ 1 + Real.log (2 * Y) by positivity)
  nlinarith

/-- The actual complex test transform in the complete small real-frequency range. -/
theorem sameSignTransform_smallFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : |t| ≤ 1) :
    ‖sameSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := sameSignTransform_norm_le g t
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1 ht

/-- The source's complete same-sign real-frequency decay estimate. -/
theorem sameSignTransform_real_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ‖sameSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  rcases le_total |t| 1 with ht | ht
  · exact sameSignTransform_smallFrequency_upper g hY ht
  · exact sameSignTransform_largeFrequency_upper g hY ht

end
end Erdos287.BesselTransform
