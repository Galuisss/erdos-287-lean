import Erdos287.ClassicalDI.IntervalMean.Partition
import Erdos287.ClassicalDI.Tests.Coercivity
import Erdos287.SpectralResolution.ComplexQuadratic

/-! Extracting the canonical half-open exceptional energy from the actual native quadratic form. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem exceptionalProfile_source_coercive {N : ℕ} (hN : 0 < N) (U Y : ℝ) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalBand) :
    Y ^ (2 * Real.sqrt (1 / 4 - r.val)) / 16 ≤
      -(CorrectedBound.sameSignExceptionalProfile hN U (Tests.logTest Y hY) hY r).re := by
  rw [CorrectedBound.sameSignExceptionalProfile_apply hN U _ hY r ⟨hr.1, hr.2.le⟩]
  have hs := exceptionalBand_parameter hr
  exact Tests.logTest_exceptional_coercive hY hs.1 hs.2

theorem surfaceMass_le_source_pairing {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (Y : ℝ) (hY : 1 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceMass hN Y I a hn0 ≤ -16 * (exceptionalPairing (Tests.logTest Y hY) hY hN U I a a hn0).re := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let z := CorrectedBound.exceptionalColumn hN U I a hn0
  let f := CorrectedBound.sameSignExceptionalProfile hN U (Tests.logTest Y hY) hY
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => 16 * -(f r).re, by fun_prop⟩
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have he : (∫ r, exceptionalGrowthProfile M Y hY0 r ∂scalarMeasure M hM z) = surfaceMass hN Y I a hn0 :=
    CorrectedBound.spectral_growth_mass_eq hN U hU hY0 I a hn0
  have hright : -16 * (exceptionalPairing (Tests.logTest Y hY) hY hN U I a a hn0).re =
      ∫ r, F r ∂scalarMeasure M hM z := by
    unfold exceptionalPairing
    rw [complexContinuousCalculus_re_inner]
    change -16 * (∫ r, (f r).re ∂scalarMeasure M hM z) = ∫ r, 16 * -(f r).re ∂scalarMeasure M hM z
    rw [integral_const_mul, integral_neg]
    ring
  rw [← he, hright]
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM z
    (CorrectedBound.exceptionalColumn_band hN U hU I a hn0) exceptionalBand measurableSet_exceptionalBand
    (surfaceSpectralProjection_idempotent hN _ _ _)
  apply integral_mono_ae
    (((BoundedBorelFunction.ofContinuous (exceptionalGrowthProfile M Y hY0)).memLp _).integrable (by norm_num))
    (((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num))
  filter_upwards [hmem] with r hr
  have hp := exceptionalProfile_source_coercive hN U Y hY r hr
  change Y ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ 16 * -(f r).re
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hp

end
end Erdos287.ClassicalDI.IntervalMean
