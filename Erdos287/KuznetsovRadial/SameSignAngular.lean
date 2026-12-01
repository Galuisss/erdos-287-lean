import Erdos287.KuznetsovRadial.SameSignPoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Exact angular Fourier averaging of the native zero-order J kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma integral_cos_cos_eq_nativeJNat_zero (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.cos (z * (Real.cos θ : ℂ))) =
      (Real.pi : ℂ) * nativeJNat 0 z := by
  let f : ℝ → ℂ := fun θ => Complex.cos (z * (Real.sin θ : ℂ))
  have hp : Function.Periodic f Real.pi := by
    intro θ
    simp only [f, Real.sin_add_pi, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  have he : (fun θ : ℝ => Complex.cos (z * (Real.cos θ : ℂ))) =
      fun θ : ℝ => f (θ + Real.pi / 2) := by
    funext θ
    simp only [f, Real.sin_add_pi_div_two]
  rw [he, intervalIntegral.integral_comp_add_right]
  have hh := hp.intervalIntegral_add_eq (Real.pi / 2) 0
  have hbounds : Real.pi + Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
  rw [zero_add, hbounds]
  rw [hh]
  simpa only [f, zero_add] using integral_cos_sin_eq_nativeJNat_zero z

lemma integral_sin_cos_eq_zero (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.sin (z * (Real.cos θ : ℂ))) = 0 := by
  let f : ℝ → ℂ := fun θ => Complex.sin (z * (Real.cos θ : ℂ))
  have he (θ : ℝ) : f (Real.pi - θ) = -f θ := by
    simp only [f, Real.cos_pi_sub, Complex.ofReal_neg, mul_neg, Complex.sin_neg]
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) f Real.pi
  simp_rw [he] at hh
  rw [intervalIntegral.integral_neg] at hh
  simp only [sub_self, sub_zero] at hh
  change (∫ θ : ℝ in 0..Real.pi, f θ) = 0
  linear_combination -hh / 2

lemma integral_exp_cos_half (z : ℂ) :
    (∫ θ : ℝ in 0..Real.pi, Complex.exp ((z * (Real.cos θ : ℂ)) * Complex.I)) =
      (Real.pi : ℂ) * nativeJNat 0 z := by
  simp_rw [Complex.exp_mul_I]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    integral_sin_cos_eq_zero, zero_mul, add_zero, integral_cos_cos_eq_nativeJNat_zero]
  · exact (by fun_prop : Continuous (fun θ : ℝ => Complex.cos (z * (Real.cos θ : ℂ)))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ : ℝ => Complex.sin (z * (Real.cos θ : ℂ)) * Complex.I)).intervalIntegrable _ _

/-- The actual Fourier angular average on the full polar angle interval. -/
theorem integral_exp_cos_eq_nativeJNat_zero (z : ℂ) :
    (∫ θ : ℝ in -Real.pi..Real.pi, Complex.exp ((z * (Real.cos θ : ℂ)) * Complex.I)) =
      (2 * Real.pi : ℂ) * nativeJNat 0 z := by
  let f : ℝ → ℂ := fun θ => Complex.exp ((z * (Real.cos θ : ℂ)) * Complex.I)
  have hc : Continuous f := by fun_prop
  have he : (∫ θ : ℝ in -Real.pi..0, f θ) = ∫ θ : ℝ in 0..Real.pi, f θ := by
    have hh := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f
    simpa only [f, Real.cos_neg, neg_zero] using hh.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi), he]
  change (∫ θ : ℝ in 0..Real.pi, f θ) + (∫ θ : ℝ in 0..Real.pi, f θ) = _
  rw [show (∫ θ : ℝ in 0..Real.pi, f θ) = (Real.pi : ℂ) * nativeJNat 0 z by
    exact integral_exp_cos_half z]
  push_cast
  ring

end

end Erdos287.KuznetsovRadial
