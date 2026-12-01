import Erdos287.ClassicalDI.Bessel.Difference
import Erdos287.BesselOrder.TestFunction

/-! The concrete test's Bessel average and the exact `dx/x` substitution. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Erdos287.BesselOrder
open scoped Topology

/-- Average against the fixed smooth probability density. -/
def logAverage (Y : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, logDensity t * f (logArgument Y t)

/-- Exact change of variable into the physical Bessel-transform measure. -/
theorem logAverage_eq_integral {Y : ℝ} (hY : 0 < Y) (f : ℝ → ℝ) :
    logAverage Y f = ∫ x in Ioi (0 : ℝ), phi Y x / x * f x := by
  have hC : 0 < 1000 * Y := by positivity
  symm
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (logDensity (Real.log x + Real.log (1000 * Y)) * f (Real.exp (Real.log x))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp [phi, hxp, Real.exp_log hxp, smul_eq_mul, div_eq_mul_inv]
      ring
    _ = ∫ t : ℝ, logDensity (t + Real.log (1000 * Y)) * f (Real.exp t) := by
      convert! integral_comp_log_Ioi_zero
        (fun t ↦ logDensity (t + Real.log (1000 * Y)) * f (Real.exp t)) using 1
    _ = logAverage Y f := by
      have he := integral_add_right_eq_self
        (fun t : ℝ ↦ logDensity t * f (logArgument Y t)) (Real.log (1000 * Y)) (μ := volume)
      convert! he using 1
      congr 1
      funext t
      simp [logArgument, Real.exp_add, Real.exp_log hC, ne_of_gt hC]

lemma logAverage_integrable {Y : ℝ} {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t))) :
    Integrable (fun t : ℝ ↦ logDensity t * f (logArgument Y t)) :=
  (logDensity_contDiff.continuous.mul hf).integrable_of_hasCompactSupport
    logDensity_hasCompactSupport.mul_right

/-- Absolute integrability in the original transform measure, by the exact log substitution. -/
theorem integrable_phi_mul {Y : ℝ} (hY : 0 < Y) {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t))) :
    IntegrableOn (fun x ↦ phi Y x / x * f x) (Ioi 0) := by
  have hC : 0 < 1000 * Y := by positivity
  have hi : Integrable (fun t : ℝ ↦
      logDensity (t + Real.log (1000 * Y)) * f (Real.exp t)) := by
    have ht := (logAverage_integrable hf).comp_add_right (Real.log (1000 * Y))
    convert! ht using 1
    funext t
    simp [logArgument, Real.exp_add, Real.exp_log hC, ne_of_gt hC]
  have hl := (integrableOn_comp_log_Ioi_zero
    (fun t ↦ logDensity (t + Real.log (1000 * Y)) * f (Real.exp t))).mpr hi
  apply hl.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxp : 0 < x := hx
  simp [phi, hxp, Real.exp_log hxp, smul_eq_mul, div_eq_mul_inv]
  ring

lemma logAverage_ge {Y C : ℝ} {f : ℝ → ℝ}
    (hf : Continuous (fun t ↦ f (logArgument Y t)))
    (hlo : ∀ t ∈ Function.support logDensity, C ≤ f (logArgument Y t)) :
    C ≤ logAverage Y f := by
  calc
    C = ∫ t : ℝ, logDensity t * C := by rw [integral_mul_const, integral_logDensity]; ring
    _ ≤ logAverage Y f := by
      apply integral_mono (logDensity_integrable.mul_const C) (logAverage_integrable hf)
      intro t
      by_cases ht : logDensity t = 0
      · simp [ht]
      · exact mul_le_mul_of_nonneg_left (hlo t ht) (logDensity_nonneg t)

/-- The actual native Bessel difference. -/
def besselDifference (r x : ℝ) : ℝ :=
  (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re

lemma continuous_besselDifference_logArgument {Y : ℝ} (hY : 0 < Y) (r : ℝ) :
    Continuous (fun t ↦ besselDifference r (logArgument Y t)) := by
  have hcurve : Continuous (fun t : ℝ ↦ (logArgument Y t : ℂ)) := by
    unfold logArgument
    fun_prop
  have hJ (z : ℂ) : Continuous (fun t : ℝ ↦ Complex.besselJ z (logArgument Y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt ((Complex.besselJ z) ∘ (fun t : ℝ ↦ (logArgument Y t : ℂ))) t
    exact ContinuousAt.comp (f := fun t : ℝ ↦ (logArgument Y t : ℂ)) (x := t)
      (Complex.analyticAt_besselJ z (Complex.ofReal_mem_slitPlane.mpr
        (logArgument_pos hY t))).continuousAt hcurve.continuousAt
  exact Complex.continuous_re.comp ((hJ (-2 * r : ℝ)).sub (hJ (2 * r : ℝ)))

theorem integrable_phi_besselDifference {Y : ℝ} (hY : 0 < Y) (r : ℝ) :
    IntegrableOn (fun x ↦ phi Y x / x * besselDifference r x) (Ioi 0) :=
  integrable_phi_mul hY (continuous_besselDifference_logArgument hY r)

/-- The source scale power survives integration against the concrete probability test. -/
theorem logAverage_besselDifference_lower {Y r : ℝ} (hY : 1 ≤ Y)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    r * Y ^ (2 * r) / 4 ≤ logAverage Y (besselDifference r) := by
  apply logAverage_ge (continuous_besselDifference_logArgument (by linarith) r)
  intro t ht
  have hb := logArgument_support_bounds hY ht
  exact native_besselJ_order_difference_lower_scale hb.1 hb.2.1 hr hr'
    (by linarith) hb.2.2

end
end Erdos287.ClassicalDI.Bessel
