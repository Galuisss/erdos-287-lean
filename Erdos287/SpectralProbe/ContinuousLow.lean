import Erdos287.SpectralProbe.ContinuousHigh
import Erdos287.SpectralProbe.SmallFrequency

/-! The actual low-frequency probe integrated against scalar spectral measure. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselConnection BesselTransform SpectralResolution
open scoped Topology

lemma regularAverage_continuous {u : ℝ} (hu : 0 < u) : Continuous (fun t => regularAverage t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold regularAverage
  let a : ℝ := 2 * Real.pi * u
  have ha : 0 < a := by dsimp only [a]; positivity
  apply continuousAt_of_dominated
    (bound := fun s => probeR (s / u) * SpectralKernel.K 0 a / s)
  · exact Eventually.of_forall (fun t => (integrable_regularAverage t hu).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro v
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    by_cases hz : probeR (s / u) = 0
    · simp only [hz, zero_mul, zero_div, norm_zero, le_refl]
    · have hcut := probeR_scaled_support hu hz
      have hx : 0 < 2 * Real.pi * s := by positivity
      have hkn : ‖kCosine v (2 * Real.pi * s)‖ ≤ SpectralKernel.K 0 (2 * Real.pi * s) := by
        have hh := norm_K_le_realK ((v : ℂ) * Complex.I) hx
        simpa only [K_imag_eq_kCosine, Complex.norm_real, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero] using hh
      have hxy : a ≤ 2 * Real.pi * s := mul_le_mul_of_nonneg_left hcut.1 (by positivity)
      have heq : probeR (s / u) * kCosine v (2 * Real.pi * s) / s =
          (probeR (s / u) / s) * kCosine v (2 * Real.pi * s) := by ring
      rw [heq, norm_mul, Real.norm_of_nonneg (div_nonneg (probeR_nonneg (s / u)) hs0.le)]
      have hh := mul_le_mul_of_nonneg_left (hkn.trans (realK_antitone_argument 0 ha hxy))
        (div_nonneg (probeR_nonneg (s / u)) hs0.le)
      convert hh using 1; ring
  · exact integrable_probe_times hu continuousOn_const
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hx : 0 < 2 * Real.pi * s := by positivity
    have hK : ContinuousAt (fun v : ℝ => K ((v : ℂ) * Complex.I) (2 * Real.pi * s)) t :=
      (hasDerivAt_K_order ((t : ℂ) * Complex.I) hx).continuousAt.comp
        (f := fun v : ℝ => (v : ℂ) * Complex.I)
        (Complex.continuous_ofReal.mul_const Complex.I).continuousAt
    have hc : ContinuousAt (fun v : ℝ => kCosine v (2 * Real.pi * s)) t := by
      have hh := Complex.continuous_re.continuousAt.comp hK
      change ContinuousAt (fun v : ℝ => (K ((v : ℂ) * Complex.I) (2 * Real.pi * s)).re) t at hh
      have he : (fun v : ℝ => (K ((v : ℂ) * Complex.I) (2 * Real.pi * s)).re) =
          fun v : ℝ => kCosine v (2 * Real.pi * s) := by
        funext v
        rw [K_imag_eq_kCosine, Complex.ofReal_re]
      rwa [he] at hh
    exact (continuousAt_const.mul hc).div_const s

lemma regularAverage_weight_lower {t : ℝ} (ht : |t| ≤ 10) :
    1 / Real.cosh (Real.pi * t) ≤ Real.exp 260000 * ‖(regularAverage t 10000 : ℂ)‖ ^ 2 := by
  have hA := regularAverage_smallFrequency_lower ht
  have hA0 : 0 ≤ regularAverage t 10000 := (Real.exp_pos _).le.trans hA
  have hsq := pow_le_pow_left₀ (Real.exp_pos (-130000)).le hA 2
  have he : Real.exp 260000 * Real.exp (-130000) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hh := mul_le_mul_of_nonneg_left hsq (Real.exp_pos 260000).le
  rw [he] at hh
  have hw : 1 / Real.cosh (Real.pi * t) ≤ 1 :=
    (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
  rw [Complex.norm_real, Real.norm_of_nonneg hA0]
  exact hw.trans hh

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def lowAverageProfile (R : H →L[ℂ] H) : C(spectrum ℝ R, ℂ) :=
  ⟨fun t => (regularAverage (Real.sqrt (t.val - 1 / 4)) 10000 : ℂ),
    Complex.continuous_ofReal.comp ((regularAverage_continuous (by norm_num : (0 : ℝ) < 10000)).comp
      (Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const)))⟩

theorem continuous_low_spectral_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (hrange : ∀ᵐ r ∂scalarMeasure R hR u, Real.sqrt (r.val - 1 / 4) ≤ 10) :
    (∫ r, regularSpectralWeight R r ∂scalarMeasure R hR u) ≤
      Real.exp 260000 * ‖complexContinuousCalculus R hR (lowAverageProfile R) u‖ ^ 2 := by
  rw [← spectrumComplexBorelCalculus_continuous]
  apply spectrumComplexBorelCalculus_weighted_bound
  filter_upwards [hrange] with r hr
  exact regularAverage_weight_lower (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])

end Spectrum

end

end Erdos287.SpectralProbe
