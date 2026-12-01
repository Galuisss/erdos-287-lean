import Erdos287.KuznetsovRadial.WatsonProduct
import Erdos287.BesselConnection.DifferentialEquation
import Erdos287.SpectralKernel.ComplexWhittaker

/-! Uniform absolutely integrable envelopes for the native Watson product kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

/-- Exponential damping with an arbitrary positive lower argument. -/
theorem realK_exponential_upper {c x : ℝ} (r : ℝ) (hc : 0 < c) (hcx : c ≤ x) :
    SpectralKernel.K r x ≤ Real.exp (-x / 2) * SpectralKernel.K r (c / 2) := by
  have hx : 0 < x := hc.trans_le hcx
  have hpoint (v : ℝ) : SpectralKernel.integrand r x v ≤
      Real.exp (-x / 2) * SpectralKernel.integrand r (c / 2) v := by
    have hm := mul_nonneg (sub_nonneg.mpr hcx) (sub_nonneg.mpr (Real.one_le_cosh v))
    have ha : -x * Real.cosh v ≤ -x / 2 + -(c / 2) * Real.cosh v := by
      nlinarith [Real.one_le_cosh v, mul_nonneg hx.le (sub_nonneg.mpr (Real.one_le_cosh v))]
    calc
      _ ≤ (Real.exp (-x / 2) * Real.exp (-(c / 2) * Real.cosh v)) *
          Real.cosh (r * v) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (Real.cosh_pos _).le
      _ = _ := by unfold SpectralKernel.integrand; ring
  simpa only [integral_const_mul, SpectralKernel.K] using
    integral_mono (SpectralKernel.integrable_integrand r hx)
      ((SpectralKernel.integrable_integrand r (half_pos hc)).const_mul
        (Real.exp (-x / 2))) hpoint

lemma norm_secondDerivative_le_realK (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖BesselConnection.secondDerivative ν x‖ ≤ SpectralKernel.K (|ν.re| + 2) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), ‖BesselConnection.secondIntegrand ν x v‖ :=
      norm_integral_le_integral_norm _
    _ ≤ SpectralKernel.K (|ν.re| + 2) x := by
      apply integral_mono_ae (BesselConnection.integrable_secondIntegrand ν hx).norm
        (SpectralKernel.integrable_integrand (|ν.re| + 2) hx)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      exact BesselConnection.norm_secondIntegrand_le ν le_rfl hv

/-- One constant controls K and its two argument derivatives uniformly. -/
def watsonBoundConstant (ν : ℂ) (c : ℝ) : ℝ :=
  1 + SpectralKernel.K ν.re (c / 2) +
    SpectralKernel.K (|ν.re| + 1) (c / 2) +
    SpectralKernel.K (|ν.re| + 2) (c / 2)

lemma watsonBoundConstant_pos (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    0 < watsonBoundConstant ν c := by
  unfold watsonBoundConstant
  linarith [SpectralKernel.K_pos ν.re (half_pos hc),
    SpectralKernel.K_pos (|ν.re| + 1) (half_pos hc),
    SpectralKernel.K_pos (|ν.re| + 2) (half_pos hc)]

theorem nativeK_cosh_uniform_bounds (ν : ℂ) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (u : ℝ) :
    ‖BesselTransform.K ν (d * Real.cosh u)‖ ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) ∧
    ‖BesselConnection.firstDerivative ν (d * Real.cosh u)‖ ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) ∧
    ‖BesselConnection.secondDerivative ν (d * Real.cosh u)‖ ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) := by
  have hd : 0 < d := hc.trans_le hcd
  have hx : 0 < d * Real.cosh u := mul_pos hd (Real.cosh_pos u)
  have hcx : c ≤ d * Real.cosh u :=
    hcd.trans (le_mul_of_one_le_right hd.le (Real.one_le_cosh u))
  have he : Real.exp (-(d * Real.cosh u) / 2) ≤
      Real.exp (-(c / 2) * Real.cosh u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hcd (Real.cosh_pos u).le]
  have hp0 := (SpectralKernel.K_pos ν.re (half_pos hc)).le
  have hp1 := (SpectralKernel.K_pos (|ν.re| + 1) (half_pos hc)).le
  have hp2 := (SpectralKernel.K_pos (|ν.re| + 2) (half_pos hc)).le
  have h0 : SpectralKernel.K ν.re (c / 2) ≤ watsonBoundConstant ν c := by
    unfold watsonBoundConstant; linarith
  have h1 : SpectralKernel.K (|ν.re| + 1) (c / 2) ≤ watsonBoundConstant ν c := by
    unfold watsonBoundConstant; linarith
  have h2 : SpectralKernel.K (|ν.re| + 2) (c / 2) ≤ watsonBoundConstant ν c := by
    unfold watsonBoundConstant; linarith
  have hbound (r : ℝ) (hp : 0 ≤ SpectralKernel.K r (c / 2))
      (hr : SpectralKernel.K r (c / 2) ≤ watsonBoundConstant ν c) :
      SpectralKernel.K r (d * Real.cosh u) ≤
        watsonBoundConstant ν c * Real.exp (-(c / 2) * Real.cosh u) := by
    calc
      _ ≤ Real.exp (-(d * Real.cosh u) / 2) * SpectralKernel.K r (c / 2) :=
        realK_exponential_upper r hc hcx
      _ ≤ Real.exp (-(c / 2) * Real.cosh u) * watsonBoundConstant ν c :=
        mul_le_mul he hr hp (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  exact ⟨(BesselTransform.norm_K_le_realK ν hx).trans (hbound _ hp0 h0),
    (SpectralKernel.norm_complex_firstDerivative_le ν hx).trans (hbound _ hp1 h1),
    (norm_secondDerivative_le_realK ν hx).trans (hbound _ hp2 h2)⟩

/-- The common degree-two envelope for the two parameter derivatives. -/
def watsonEnvelope (c u : ℝ) : ℝ :=
  Real.cosh u ^ 2 * Real.exp (-(c / 2) * Real.cosh u)

lemma watsonEnvelope_pos {c : ℝ} (u : ℝ) : 0 < watsonEnvelope c u := by
  unfold watsonEnvelope
  positivity

theorem integrable_watsonEnvelope {c : ℝ} (hc : 0 < c) :
    Integrable (watsonEnvelope c) := by
  apply (BesselConnection.integrable_real_whole_majorant 2 (half_pos hc)).mono'
    (by unfold watsonEnvelope; fun_prop)
  apply Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs, abs_of_pos (watsonEnvelope_pos u)]
  unfold watsonEnvelope SpectralKernel.integrand
  have h : Real.cosh u ^ 2 ≤ Real.cosh (2 * u) := by
    rw [two_mul, Real.cosh_add]
    nlinarith [sq_nonneg (Real.sinh u)]
  nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-(c / 2) * Real.cosh u)).le]

end

end Erdos287.KuznetsovRadial
