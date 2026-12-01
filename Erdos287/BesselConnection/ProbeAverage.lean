import Erdos287.BesselConnection.ProbeGammaKernel

/-! A quantitative matched high-frequency average of the genuine imaginary-order K kernel. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform
open scoped Topology

def highFrequencyAverage (t tstar : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) (Real.log 2),
    (logProbe v : ℂ) * logPhase tstar v * K ((t : ℂ) * Complex.I) (highArgument v)

def highLeadingAverage (t tstar : ℝ) : ℂ :=
  ∫ v in Icc (0 : ℝ) (Real.log 2),
    (logProbe v : ℂ) * logPhase tstar v * highLeading t v

lemma logPhase_mul (k l v : ℝ) : logPhase k v * logPhase l v = logPhase (k + l) v := by
  unfold logPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma continuous_highLeading (t : ℝ) : Continuous (highLeading t) :=
  ((continuous_logPhase (-t)).const_mul _).add ((continuous_logPhase t).const_mul _)

lemma continuous_highKernel (t : ℝ) :
    Continuous (fun v => K ((t : ℂ) * Complex.I) (highArgument v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (BesselConnection.hasDerivAt_K _ (highArgument_pos v)).continuousAt.comp
  unfold highArgument
  fun_prop

lemma integrable_highLeadingAverage (t tstar : ℝ) :
    IntegrableOn (fun v => (logProbe v : ℂ) * logPhase tstar v * highLeading t v)
      (Icc 0 (Real.log 2)) :=
  (((Complex.continuous_ofReal.comp continuous_logProbe).mul (continuous_logPhase tstar)).mul
    (continuous_highLeading t)).continuousOn.integrableOn_compact isCompact_Icc

lemma integrable_highFrequencyAverage (t tstar : ℝ) :
    IntegrableOn (fun v => (logProbe v : ℂ) * logPhase tstar v *
      K ((t : ℂ) * Complex.I) (highArgument v)) (Icc 0 (Real.log 2)) :=
  (((Complex.continuous_ofReal.comp continuous_logProbe).mul (continuous_logPhase tstar)).mul
    (continuous_highKernel t)).continuousOn.integrableOn_compact isCompact_Icc

lemma highLeadingAverage_eq (t tstar : ℝ) :
    highLeadingAverage t tstar =
      highCoefficientMinus t * probeFourier (tstar - t) +
        highCoefficientPlus t * probeFourier (tstar + t) := by
  unfold highLeadingAverage
  calc
    _ = ∫ v in Icc (0 : ℝ) (Real.log 2),
        highCoefficientMinus t * ((logProbe v : ℂ) * logPhase (tstar - t) v) +
          highCoefficientPlus t * ((logProbe v : ℂ) * logPhase (tstar + t) v) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro v _
      calc
        _ = highCoefficientMinus t * ((logProbe v : ℂ) * (logPhase tstar v * logPhase (-t) v)) +
            highCoefficientPlus t * ((logProbe v : ℂ) * (logPhase tstar v * logPhase t v)) := by
          unfold highLeading
          ring
        _ = _ := by rw [logPhase_mul, logPhase_mul, ← sub_eq_add_neg]
    _ = _ := by
      rw [integral_add ((integrable_logProbe_phase (tstar - t)).const_mul _)
        ((integrable_logProbe_phase (tstar + t)).const_mul _), integral_const_mul, integral_const_mul]
      rfl

lemma norm_highAverage_sub_leading_le {t : ℝ} (ht : t ≠ 0) (tstar : ℝ) :
    ‖highFrequencyAverage t tstar - highLeadingAverage t tstar‖ ≤
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
  have he : highFrequencyAverage t tstar - highLeadingAverage t tstar =
      ∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase tstar v *
        (K ((t : ℂ) * Complex.I) (highArgument v) - highLeading t v) := by
    rw [highFrequencyAverage, highLeadingAverage,
      ← integral_sub (integrable_highFrequencyAverage t tstar) (integrable_highLeadingAverage t tstar)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    ring
  have hb : IntegrableOn (fun v => logProbe v * (‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000))
      (Icc 0 (Real.log 2)) :=
    (continuous_logProbe.mul_const _).continuousOn.integrableOn_compact isCompact_Icc
  have hm : (∫ v in Icc (0 : ℝ) (Real.log 2),
      logProbe v * (‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000)) =
      ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 10000 := by
    rw [integral_mul_const, integral_logProbe, one_mul]
  rw [he, ← hm]
  apply norm_integral_le_of_norm_le hb
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  rw [norm_mul, norm_mul, norm_logPhase, mul_one, Complex.norm_of_nonneg (logProbe_nonneg v)]
  exact mul_le_mul_of_nonneg_left (norm_highKernel_sub_leading_le ht hv) (logProbe_nonneg v)

/-- The actual smooth matched probe detects every imaginary K order in its unit frequency window. -/
theorem highFrequencyAverage_lower {t tstar : ℝ} (ht : 10 ≤ t) (hmatch : |tstar - t| ≤ 1 / 2) :
    (3 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤ ‖highFrequencyAverage t tstar‖ := by
  have ht0 : t ≠ 0 := by linarith
  have hfreq : (39 / 2 : ℝ) ≤ |tstar + t| := by
    have h := (abs_le.mp hmatch).1
    exact (by linarith : (39 / 2 : ℝ) ≤ tstar + t).trans (le_abs_self _)
  have hgood : (9 / 10 : ℝ) ≤ ‖probeFourier (tstar - t)‖ :=
    (probeFourier_re_matched hmatch).trans (Complex.re_le_norm _)
  have hbad := (norm_probeFourier_high_lt hfreq).le
  have hA : (9 / 20 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ≤
      ‖highCoefficientMinus t * probeFourier (tstar - t)‖ := by
    rw [norm_mul, norm_highCoefficientMinus]
    nlinarith [mul_le_mul_of_nonneg_left hgood
      (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]
  have hB : ‖highCoefficientPlus t * probeFourier (tstar + t)‖ ≤
      (1 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ := by
    rw [norm_mul, norm_highCoefficientPlus]
    nlinarith [mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ / 2 by positivity)]
  have htriangle : ‖highCoefficientMinus t * probeFourier (tstar - t)‖ ≤
      ‖highLeadingAverage t tstar‖ + ‖highCoefficientPlus t * probeFourier (tstar + t)‖ := by
    rw [highLeadingAverage_eq]
    have h := norm_sub_le
      (highCoefficientMinus t * probeFourier (tstar - t) + highCoefficientPlus t * probeFourier (tstar + t))
      (highCoefficientPlus t * probeFourier (tstar + t))
    simpa only [add_sub_cancel_right] using h
  have herror := norm_highAverage_sub_leading_le ht0 tstar
  have htri2 : ‖highLeadingAverage t tstar‖ ≤ ‖highFrequencyAverage t tstar‖ +
      ‖highFrequencyAverage t tstar - highLeadingAverage t tstar‖ := by
    calc
      _ = ‖highFrequencyAverage t tstar -
          (highFrequencyAverage t tstar - highLeadingAverage t tstar)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  nlinarith [norm_nonneg (Complex.Gamma ((t : ℂ) * Complex.I))]

end
end Erdos287.SpectralProbe
