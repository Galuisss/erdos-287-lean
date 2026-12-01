import Erdos287.BesselConnection.DifferentialEquation
import Erdos287.BesselConnection.GammaLimit

/-! The first-order recurrence and the differentiated Gamma coefficient of genuine K. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def recurrenceBoundary (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.sinh (ν * (v : ℂ))

def recurrenceIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  ν * kIntegrand ν x v - (x : ℂ) * firstIntegrand ν x v - (x : ℂ) * kIntegrand (ν + 1) x v

lemma hasDerivAt_recurrenceBoundary (ν : ℂ) (x v : ℝ) :
    HasDerivAt (recurrenceBoundary ν x) (recurrenceIntegrand ν x v) v := by
  have hE := (((Real.hasDerivAt_cosh v).const_mul (-x)).exp).ofReal_comp
  have hV := (hasDerivAt_id v).ofReal_comp.const_mul ν
  have hS := (Complex.hasDerivAt_sinh (ν * (v : ℂ))).comp v hV
  have hplus : Complex.cosh ((ν + 1) * (v : ℂ)) =
      Complex.cosh (ν * (v : ℂ)) * (Real.cosh v : ℂ) +
        Complex.sinh (ν * (v : ℂ)) * (Real.sinh v : ℂ) := by
    rw [add_mul, one_mul, Complex.cosh_add, Complex.ofReal_cosh, Complex.ofReal_sinh]
  convert! hE.mul hS using 1
  simp only [recurrenceIntegrand, firstIntegrand, kIntegrand, Function.comp_apply,
    id_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, hplus]
  ring

lemma norm_recurrenceBoundary_le (ν : ℂ) (x v : ℝ) :
    ‖recurrenceBoundary ν x v‖ ≤ SpectralKernel.integrand |ν.re| x v := by
  rw [recurrenceBoundary, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have h := norm_sinh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  simpa only [SpectralKernel.integrand, cosh_abs_order] using
    mul_le_mul_of_nonneg_left h (Real.exp_pos (-x * Real.cosh v)).le

lemma tendsto_recurrenceBoundary_atTop (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (recurrenceBoundary ν x) atTop (𝓝 0) :=
  squeeze_zero_norm (norm_recurrenceBoundary_le ν x) (tendsto_real_integrand_atTop |ν.re| hx)

/-- The standard recurrence follows by integration by parts in the defining K integral. -/
theorem K_derivative_recurrence (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * firstDerivative ν x = ν * K ν x - (x : ℂ) * K (ν + 1) x := by
  have h0 := integrable_kIntegrand ν hx
  have h1 := integrable_firstIntegrand ν hx
  have hp := integrable_kIntegrand (ν + 1) hx
  have hi : IntegrableOn (recurrenceIntegrand ν x) (Ici 0) :=
    ((h0.const_mul ν).sub (h1.const_mul (x : ℂ))).sub (hp.const_mul (x : ℂ))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun v _ => hasDerivAt_recurrenceBoundary ν x v)
    (hi.mono_set Ioi_subset_Ici_self) (tendsto_recurrenceBoundary_atTop ν hx)
  simp only [recurrenceBoundary, Complex.ofReal_zero, mul_zero, Complex.sinh_zero,
    sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  change (∫ v in Ici (0 : ℝ), ν * kIntegrand ν x v -
    (x : ℂ) * firstIntegrand ν x v - (x : ℂ) * kIntegrand (ν + 1) x v) = 0 at h
  have hSub : Integrable (fun v => ν * kIntegrand ν x v - (x : ℂ) * firstIntegrand ν x v)
      (volume.restrict (Ici 0)) := by
    convert! (h0.const_mul ν).sub (h1.const_mul (x : ℂ)) using 1
  rw [integral_sub hSub (hp.const_mul (x : ℂ)),
    integral_sub (h0.const_mul ν) (h1.const_mul (x : ℂ)), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  change ν * K ν x - (x : ℂ) * firstDerivative ν x - (x : ℂ) * K (ν + 1) x = 0 at h
  linear_combination -h

/-- The differentiated leading coefficient has the Gamma normalization determined by K. -/
theorem tendsto_cpow_mul_firstDerivative {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * (x : ℂ) * firstDerivative ν x)
      (𝓝[>] 0) (𝓝 (-ν * Complex.Gamma ν / 2)) := by
  have hp : 0 < (ν + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz : ν ≠ 0 := by intro h; simp [h] at hν
  have h := ((tendsto_cpow_mul_K hν).const_mul ν).sub
    ((tendsto_cpow_mul_K hp).const_mul 2)
  have hlim : ν * (Complex.Gamma ν / 2) - 2 * (Complex.Gamma (ν + 1) / 2) =
      -ν * Complex.Gamma ν / 2 := by rw [Complex.Gamma_add_one ν hz]; ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cpow_add _ _ ha, Complex.cpow_one]
  push_cast
  have hr := K_derivative_recurrence ν hx
  linear_combination -((x : ℂ) / 2) ^ ν * hr

end
end Erdos287.BesselConnection
