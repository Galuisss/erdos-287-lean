import Erdos287.SpectralProbe.HighFrequency
import Erdos287.SpectralResolution.SpectrumComplex

/-! The matched probe lower bound integrated against genuine scalar spectral measure. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform SpectralResolution
open scoped Topology

lemma realK_antitone_argument (r : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    SpectralKernel.K r y ≤ SpectralKernel.K r x := by
  exact integral_mono (SpectralKernel.integrable_integrand r (hx.trans_le hxy))
    (SpectralKernel.integrable_integrand r hx) (fun v => SpectralKernel.integrand_antitone_argument r v hxy)

lemma highFrequencyAverage_continuous (τ : ℝ) : Continuous (fun t => highFrequencyAverage t τ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold highFrequencyAverage
  let a : ℝ := 2 * Real.pi / 1000
  have ha : 0 < a := by dsimp only [a]; positivity
  apply continuousAt_of_dominated
    (bound := fun v => logProbe v * SpectralKernel.K 0 a)
  · exact Eventually.of_forall (fun t => (integrable_highFrequencyAverage t τ).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro s
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [norm_mul, norm_mul, norm_logPhase, mul_one, Complex.norm_of_nonneg (logProbe_nonneg v)]
    have hvarg : a ≤ highArgument v := by
      have hvexp : 1 ≤ Real.exp v := Real.one_le_exp hv.1
      change a ≤ a * Real.exp v
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hvexp ha.le
    have hh := norm_K_le_realK ((s : ℂ) * Complex.I) (highArgument_pos v)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      mul_zero, zero_mul, sub_zero] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans (realK_antitone_argument 0 ha hvarg)) (logProbe_nonneg v)
  · exact (continuous_logProbe.mul_const _).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [] with v
    have hK : ContinuousAt (fun s : ℝ => K ((s : ℂ) * Complex.I) (highArgument v)) t :=
      (hasDerivAt_K_order ((t : ℂ) * Complex.I) (highArgument_pos v)).continuousAt.comp
        (f := fun s : ℝ => (s : ℂ) * Complex.I)
        (Complex.continuous_ofReal.mul_const Complex.I).continuousAt
    exact continuousAt_const.mul hK

lemma highPhysicalAverage_continuous (τ : ℝ) : Continuous (fun t => highPhysicalAverage t τ) := by
  simpa only [highPhysicalAverage_eq] using highFrequencyAverage_continuous τ

lemma highPhysicalAverage_weight_lower {t τ : ℝ} (ht : 10 ≤ t) (_hτ : 0 ≤ τ)
    (hmatch : |τ - t| ≤ 1 / 2) :
    1 / Real.cosh (Real.pi * t) ≤ (25 * (1 + τ)) * ‖highPhysicalAverage t τ‖ ^ 2 := by
  have hA := highPhysicalAverage_weighted_sq_lower ht hmatch
  have hbase := (div_le_iff₀ (by linarith : 0 < 1 + t)).mp hA
  have hconst : (100 / 9 : ℝ) * (1 + t) ≤ 25 * (1 + τ) := by
    have hh := (abs_le.mp hmatch).1
    linarith
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  have hh := mul_le_mul_of_nonneg_right hconst
    (mul_nonneg (Real.cosh_pos (Real.pi * t)).le (sq_nonneg ‖highPhysicalAverage t τ‖))
  nlinarith

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def regularSpectralWeight (R : H →L[ℂ] H) : BoundedBorelFunction (spectrum ℝ R) where
  toFun t := 1 / Real.cosh (Real.pi * Real.sqrt (t.val - 1 / 4))
  measurable := by fun_prop
  bound := 1
  norm_le t := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)

def highAverageProfile (R : H →L[ℂ] H) (τ : ℝ) : C(spectrum ℝ R, ℂ) :=
  ⟨fun t => highPhysicalAverage (Real.sqrt (t.val - 1 / 4)) τ,
    (highPhysicalAverage_continuous τ).comp (Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const))⟩

theorem continuous_high_spectral_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) ≤
      (25 * (1 + τ)) * ‖complexContinuousCalculus R hR (highAverageProfile R τ) u‖ ^ 2 := by
  rw [← spectrumComplexBorelCalculus_continuous]
  apply spectrumComplexBorelCalculus_weighted_bound
  filter_upwards [hrange] with r hr
  exact highPhysicalAverage_weight_lower hr.1 hτ hr.2

end Spectrum

end

end Erdos287.SpectralProbe
