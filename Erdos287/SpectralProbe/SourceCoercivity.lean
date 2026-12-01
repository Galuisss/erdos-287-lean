import Erdos287.SpectralProbe.SameSignExceptionalBound
import Erdos287.SpectralProbe.ExceptionalGrowth
import Erdos287.BesselTransform.SourceExceptionalSign
import Erdos287.SpectralResolution.ComplexQuadratic

/-! Extraction of the actual exceptional mass from the signed exchange-test spectral quadratic form. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma sameSignExceptionalProfile_source_coercive {N : ℕ} (hN : 0 < N) (U Y : ℝ) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalSpectralBand) :
    Y ^ (2 * Real.sqrt (1 / 4 - r.val)) / 16 ≤
      -(sameSignExceptionalProfile hN U (sourceLogTest Y hY) hY r).re := by
  rw [sameSignExceptionalProfile_apply hN U _ hY r hr]
  have hs := exceptionalSpectralBand_parameter hr
  rw [← sourceExceptionalWeight_apply Y hY hs.1 hs.2]
  exact sourceExceptionalWeight_coercive Y hY hs.1 hs.2

theorem exceptionalSurfaceMass_le_source_quadratic {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Y : ℝ) (hY : 1 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN U Y I a hn0 ≤
      -16 * (inner ℂ (exceptionalCoefficientVector hN U I a hn0)
        (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
          (sameSignExceptionalProfile hN U (sourceLogTest Y hY) hY)
          (exceptionalCoefficientVector hN U I a hn0))).re := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := exceptionalCoefficientVector hN U I a hn0
  let f := sameSignExceptionalProfile hN U (sourceLogTest Y hY) hY
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => 16 * -(f r).re, by fun_prop⟩
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  let w : ℝ → ℝ := fun x => Y ^ (2 * Real.sqrt (1 / 4 - x))
  have hw : Continuous w := (Real.continuous_const_rpow hY0.ne').comp
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM z) = exceptionalSurfaceMass hN U Y I a hn0 :=
    integral_band_scalarMeasure_projection hN U hM exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      (exceptionalSpectralBand_subset_window hU) _ w hw.stronglyMeasurable
  have hright : -16 * (inner ℂ z (complexContinuousCalculus M hM f z)).re =
      ∫ r, F r ∂scalarMeasure M hM z := by
    rw [complexContinuousCalculus_re_inner]
    change -16 * (∫ r, (f r).re ∂scalarMeasure M hM z) = ∫ r, 16 * -(f r).re ∂scalarMeasure M hM z
    rw [integral_const_mul, integral_neg]
    ring
  rw [← he, hright]
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM z (exceptionalCoefficientVector_band hN U hU I a hn0)
    exceptionalSpectralBand measurableSet_exceptionalSpectralBand (surfaceSpectralProjection_idempotent hN _ _ _)
  apply integral_mono_ae
    (((BoundedBorelFunction.ofContinuous (exceptionalGrowthProfile M Y hY0)).memLp _).integrable (by norm_num))
    (((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num))
  filter_upwards [hmem] with r hr
  have hp := sameSignExceptionalProfile_source_coercive hN U Y hY r hr
  change Y ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ 16 * -(f r).re
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hp

end
end Erdos287.SpectralProbe
