import Erdos287.BesselConnection.ProbeLog

/-! Matched and unmatched Fourier bounds for the actual smooth logarithmic probe. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

lemma integrable_logPhase (k : ℝ) : IntegrableOn (logPhase k) (Icc 0 (Real.log 2)) :=
  (continuous_logPhase k).continuousOn.integrableOn_compact isCompact_Icc

lemma integrable_logProbe_phase (k : ℝ) :
    IntegrableOn (fun v => (logProbe v : ℂ) * logPhase k v) (Icc 0 (Real.log 2)) :=
  ((Complex.continuous_ofReal.comp continuous_logProbe).mul
    (continuous_logPhase k)).continuousOn.integrableOn_compact isCompact_Icc

lemma integral_log_interval_one : (∫ _v in Icc (0 : ℝ) (Real.log 2), (1 : ℝ)) = Real.log 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le log_two_pos.le]
  simp

lemma hardFourier_eq {k : ℝ} (hk : k ≠ 0) :
    hardFourier k = (logPhase k (Real.log 2) - 1) / ((k : ℂ) * Complex.I) := by
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero
  have hd (v : ℝ) : HasDerivAt (fun v => logPhase k v / ((k : ℂ) * Complex.I)) (logPhase k v) v := by
    have harg := (((hasDerivAt_id v).const_mul k).ofReal_comp).mul_const Complex.I
    have h := harg.cexp.div_const ((k : ℂ) * Complex.I)
    convert! h using 1
    simp only [logPhase, id_eq, mul_one]
    field_simp [Complex.ofReal_ne_zero.mpr hk]
  rw [hardFourier, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le log_two_pos.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((continuous_logPhase k).intervalIntegrable 0 (Real.log 2))]
  simp only [logPhase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  ring

lemma norm_hardFourier_le {k : ℝ} (hk : k ≠ 0) : ‖hardFourier k‖ ≤ 2 / |k| := by
  rw [hardFourier_eq hk, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  apply div_le_div_of_nonneg_right _ (abs_nonneg k)
  have h := norm_sub_le (logPhase k (Real.log 2)) 1
  norm_num only [norm_logPhase, norm_one] at h
  exact h

lemma norm_edgeFourier_le (k : ℝ) :
    ‖∫ v in Icc (0 : ℝ) (Real.log 2), ((1 - logRaw v : ℝ) : ℂ) * logPhase k v‖ ≤
      Real.log 2 - mass := by
  have hb : IntegrableOn (fun v => 1 - logRaw v) (Icc 0 (Real.log 2)) :=
    (continuous_const.sub continuous_logRaw).continuousOn.integrableOn_compact isCompact_Icc
  have hr : (∫ v in Icc (0 : ℝ) (Real.log 2), 1 - logRaw v) = Real.log 2 - mass := by
    rw [integral_sub (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (continuous_logRaw.continuousOn.integrableOn_compact isCompact_Icc),
      integral_log_interval_one, integral_logRaw]
  rw [← hr]
  apply norm_integral_le_of_norm_le hb
  apply Eventually.of_forall
  intro v
  rw [norm_mul, norm_logPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (logRaw_bounds v).2)]

lemma probeFourier_eq_hard_sub_edge (k : ℝ) :
    probeFourier k = (hardFourier k -
      ∫ v in Icc (0 : ℝ) (Real.log 2), ((1 - logRaw v : ℝ) : ℂ) * logPhase k v) / (mass : ℂ) := by
  have hedge : IntegrableOn
      (fun v => ((1 - logRaw v : ℝ) : ℂ) * logPhase k v) (Icc 0 (Real.log 2)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_logRaw)).mul
      (continuous_logPhase k)).continuousOn.integrableOn_compact isCompact_Icc
  rw [hardFourier, ← integral_sub (integrable_logPhase k) hedge, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  simp only [logProbe, probeR, logRaw, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

lemma norm_probeFourier_le (k : ℝ) (hk : k ≠ 0) :
    ‖probeFourier k‖ ≤ (2 / |k| + (Real.log 2 - mass)) / mass := by
  rw [probeFourier_eq_hard_sub_edge k, norm_div, Complex.norm_of_nonneg mass_pos.le]
  apply div_le_div_of_nonneg_right _ mass_pos.le
  exact (norm_sub_le _ _).trans (add_le_add (norm_hardFourier_le hk) (norm_edgeFourier_le k))

/-- The phase opposite to the high-frequency matched branch contributes less than one fifth. -/
theorem norm_probeFourier_high_lt {k : ℝ} (hk : (39 / 2 : ℝ) ≤ |k|) :
    ‖probeFourier k‖ < 1 / 5 := by
  have hk0 : k ≠ 0 := by intro h; subst k; norm_num at hk
  apply (norm_probeFourier_le k hk0).trans_lt
  apply (div_lt_iff₀ mass_pos).mpr
  have hfrac : 2 / |k| ≤ (4 / 39 : ℝ) := by
    have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) < 39 / 2 by norm_num) hk
    norm_num at h
    exact h
  nlinarith [probe_edge_mass_le, mass_lower]

/-- A phase mismatch of at most one half retains more than nine tenths of the probe's mass. -/
theorem probeFourier_re_matched {k : ℝ} (hk : |k| ≤ 1 / 2) :
    (9 / 10 : ℝ) ≤ (probeFourier k).re := by
  have he : (probeFourier k).re =
      ∫ v in Icc (0 : ℝ) (Real.log 2), logProbe v * Real.cos (k * v) := by
    change RCLike.re (∫ v in Icc (0 : ℝ) (Real.log 2), (logProbe v : ℂ) * logPhase k v) = _
    rw [← integral_re (integrable_logProbe_phase k)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    change ((logProbe v : ℂ) * logPhase k v).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      logPhase, Complex.exp_ofReal_mul_I_re]
  rw [he]
  have hmass : (∫ v in Icc (0 : ℝ) (Real.log 2), (9 / 10 : ℝ) * logProbe v) = 9 / 10 := by
    rw [integral_const_mul, integral_logProbe, mul_one]
  rw [← hmass]
  apply integral_mono_ae
    ((continuous_const.mul continuous_logProbe).continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_logProbe.mul (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' : v ≤ (7 / 10 : ℝ) := hv.2.trans (by linarith [Real.log_two_lt_d9])
  have harg : |k * v| ≤ (7 / 20 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hv.1]
    calc
      _ ≤ (1 / 2 : ℝ) * v := mul_le_mul_of_nonneg_right hk hv.1
      _ ≤ _ := by linarith
  have hsq : (k * v) ^ 2 ≤ (7 / 20 : ℝ) ^ 2 := by
    nlinarith [(abs_le.mp harg).1, (abs_le.mp harg).2]
  have hcos : (9 / 10 : ℝ) ≤ Real.cos (k * v) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := k * v)]
  change (9 / 10 : ℝ) * logProbe v ≤ logProbe v * Real.cos (k * v)
  nlinarith [mul_le_mul_of_nonneg_left hcos (logProbe_nonneg v)]

end
end Erdos287.SpectralProbe
