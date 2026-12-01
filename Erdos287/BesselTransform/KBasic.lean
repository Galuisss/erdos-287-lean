import Erdos287.BesselTransform.Basic
import Erdos287.SpectralKernel.Basic

/-! The actual modified Bessel K integral and DI (1.23), for complex test functions. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

/-- The standard half-line integral for the modified Bessel function of complex order. -/
def kIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.cosh (ν * (v : ℂ))

/-- The genuine standard `K_ν(x)`, with its usual half-line normalization. -/
def K (ν : ℂ) (x : ℝ) : ℂ := ∫ v in Ici (0 : ℝ), kIntegrand ν x v

lemma norm_cosh_le_real_cosh (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h := norm_add_le (Complex.exp z) (Complex.exp (-z))
  simpa only [Complex.norm_exp, Complex.neg_re] using h

lemma continuous_kIntegrand (ν : ℂ) (x : ℝ) : Continuous (kIntegrand ν x) := by
  unfold kIntegrand
  fun_prop

lemma norm_kIntegrand_le (ν : ℂ) (x v : ℝ) :
    ‖kIntegrand ν x v‖ ≤ SpectralKernel.integrand ν.re x v := by
  rw [kIntegrand, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have h := norm_cosh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- Absolute convergence of the genuine K integral for every complex order and positive argument. -/
theorem integrable_kIntegrand (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (kIntegrand ν x) (Ici 0) := by
  apply (SpectralKernel.integrable_integrand ν.re hx).mono'
    (continuous_kIntegrand ν x).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_kIntegrand_le ν x)

lemma norm_K_le_realK (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖K ν x‖ ≤ SpectralKernel.K ν.re x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖kIntegrand ν x v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Ici (0 : ℝ), SpectralKernel.integrand ν.re x v :=
      integral_mono (integrable_kIntegrand ν hx).norm (SpectralKernel.integrable_integrand ν.re hx)
        (norm_kIntegrand_le ν x)
    _ = _ := rfl

/-- Exact agreement with the existing positive real-order K kernel. -/
theorem K_ofReal (r x : ℝ) : K (r : ℂ) x = (SpectralKernel.K r x : ℂ) := by
  rw [K, SpectralKernel.K, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  unfold kIntegrand SpectralKernel.integrand
  push_cast
  rfl

/-- On the imaginary-order line this is the standard exponentially damped cosine integral. -/
theorem K_imag (y x : ℝ) :
    K ((y : ℂ) * Complex.I) x =
      ((∫ v in Ici (0 : ℝ), Real.exp (-x * Real.cosh v) * Real.cos (y * v) : ℝ) : ℂ) := by
  rw [K, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ici
  intro v _
  unfold kIntegrand
  have he : (y : ℂ) * Complex.I * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  push_cast
  rfl

/-- The native DI (1.23) opposite-sign transform, with its exact `4/π` normalization. -/
def oppositeSignTransform (g : ℝ → ℂ) (t : ℂ) : ℂ :=
  (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * t) *
    ∫ x in Ioi (0 : ℝ), K (2 * Complex.I * t) x * (g x / (x : ℂ))

def oppositeSignKernel (t : ℂ) (x : ℝ) : ℂ :=
  (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * t) * K (2 * Complex.I * t) x

lemma oppositeSignTransform_eq_logIntegral {Y : ℝ} (g : LogTest Y) (t : ℂ) :
    oppositeSignTransform g.physical t =
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) * g.profile u := by
  rw [oppositeSignTransform, ← integral_const_mul]
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (oppositeSignKernel t (Real.exp (Real.log x)) * g.profile (Real.log x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp only [LogTest.physical, ite_eq_left hxp, Real.exp_log hxp, oppositeSignKernel,
        Algebra.smul_def]
      push_cast
      ring_nf; rfl
    _ = _ := by
      convert! integral_comp_log_Ioi_zero
        (fun u ↦ oppositeSignKernel t (Real.exp u) * g.profile u) using 1

end
end Erdos287.BesselTransform
