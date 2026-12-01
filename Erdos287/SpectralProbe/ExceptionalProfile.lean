import Erdos287.SpectralProbe.SubbandNative

/-! The native real-order profile and its explicit exceptional spectral weight. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

lemma complexProbeAverage_real_scaledProbe (k : ℝ → ℝ) (u : ℝ) :
    complexProbeAverage (scaledProbe u) k = (realProbeAverage k u : ℂ) := by
  unfold complexProbeAverage realProbeAverage scaledProbe probe
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
  ring

lemma nativeProbeProfile_exceptional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (p : C(K, ℝ)) {r : K} (hr : p r ≤ 1 / 4) {u : ℝ} (hu : 0 < u) :
    nativeProbeProfile p (scaledProbe u) r = (besselAverage (Real.sqrt (1 / 4 - p r)) u : ℂ) := by
  rw [nativeProbeProfile_apply p (scaledProbe_continuous u) hu (fun s hs => scaledProbe_support hu hs) r]
  simp only [spectralOrder_of_le hr, BesselTransform.K_ofReal, Complex.ofReal_re]
  rw [complexProbeAverage_real_scaledProbe]
  rfl

def exceptionalWeightProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) : C(spectrum ℝ R, ℝ) :=
  ⟨fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r.val)), by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)))⟩

def exceptionalSpectralBand : Set ℝ := Icc (1 / 4 - (7 / 64 : ℝ) ^ 2) (1 / 4)

lemma measurableSet_exceptionalSpectralBand : MeasurableSet exceptionalSpectralBand := measurableSet_Icc

lemma exceptionalSpectralBand_subset_band : exceptionalSpectralBand ⊆ Icc 0 (1 / 4) := by
  intro r hr
  exact ⟨by norm_num [exceptionalSpectralBand] at hr; linarith [hr.1], hr.2⟩

lemma exceptionalSpectralBand_parameter {r : ℝ} (hr : r ∈ exceptionalSpectralBand) :
    0 ≤ Real.sqrt (1 / 4 - r) ∧ Real.sqrt (1 / 4 - r) ≤ 7 / 64 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hs : 1 / 4 - r ≤ (7 / 64 : ℝ) ^ 2 := by have hh := hr.1; linarith
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 64))

end

end Erdos287.SpectralProbe
