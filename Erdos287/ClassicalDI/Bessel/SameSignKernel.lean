import Erdos287.ClassicalDI.Bessel.UpperKernel
import Erdos287.ClassicalDI.Bessel.SourceLower
import Erdos287.BesselTransform.Kernel

namespace Erdos287.ClassicalDI.Bessel

noncomputable section
open Erdos287.BesselTransform Erdos287.BesselSeries MeasureTheory Set
open scoped Topology

lemma sameSignKernel_exceptional {x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sameSignKernel ((r : ℂ) * Complex.I) x =
      (-(Real.pi / (2 * Real.sin (Real.pi * r))) * (J x (-2 * r) - J x (2 * r)) : ℝ) := by
  have hord₁ : 2 * Complex.I * ((r : ℂ) * Complex.I) = ((-2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hord₂ : -2 * Complex.I * ((r : ℂ) * Complex.I) = ((2 * r : ℝ) : ℂ) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  have hsinh : Complex.sinh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) =
      (Real.sin (Real.pi * r) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hsin : (Real.sin (Real.pi * r) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_exceptional_pos hr hr').ne'
  have ht0 : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') Complex.I_ne_zero
  rw [sameSignKernel, ite_eq_right ht0, hord₁, hord₂, hsinh,
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  push_cast
  field_simp [hsin, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma exceptional_coefficient_mul_order_le_one {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    Real.pi / (2 * Real.sin (Real.pi * r)) * r ≤ 1 := by
  have hs := sin_exceptional_pos hr hr'
  have hlo : 2 * r ≤ Real.sin (Real.pi * r) := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * r by positivity)
      (show Real.pi * r ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
    rwa [he] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi * r))).mpr
  nlinarith [Real.pi_lt_four]

/-- A pointwise upper bound after cancellation of the small-order denominator. -/
theorem norm_sameSignKernel_exceptional_le {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ‖sameSignKernel ((r : ℂ) * Complex.I) x‖ ≤
      72 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have hs := sin_exceptional_pos hr hr'
  have hc : 0 < Real.pi / (2 * Real.sin (Real.pi * r)) := by positivity
  rw [sameSignKernel_exceptional hx hr hr', Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_pos hc]
  have hd := abs_J_order_difference_upper hx hx' hr.le hr'
  have hL : 0 ≤ Real.log (2 / x) + 4 := by
    have h := log_argument_le_neg_four hx hx'
    rw [Real.log_div hx.ne' (by norm_num)] at h
    rw [Real.log_div (by norm_num) hx.ne']
    linarith
  calc
    _ ≤ (Real.pi / (2 * Real.sin (Real.pi * r))) *
        (72 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4)) :=
      mul_le_mul_of_nonneg_left hd hc.le
    _ = 72 * (Real.pi / (2 * Real.sin (Real.pi * r)) * r) *
        (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by ring
    _ ≤ _ := by
      have h := exceptional_coefficient_mul_order_le_one hr hr'
      gcongr
      nlinarith

/-- A pointwise bound on the concrete native logarithmic kernel controls the actual transform. -/
theorem sameSignTransform_norm_le {Y : ℝ} (g : LogTest Y) (t : ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ u ∈ Function.support g.profile,
      ‖sameSignKernel t (Real.exp u)‖ ≤ C) :
    ‖sameSignTransform g.physical t‖ ≤ C * derivativeBudget g := by
  rw [sameSignTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC


end
end Erdos287.ClassicalDI.Bessel
