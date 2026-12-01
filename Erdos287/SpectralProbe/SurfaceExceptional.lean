import Erdos287.SpectralProbe.ContinuousExceptional
import Erdos287.SpectralProbe.BandIntegral

/-! The exceptional weighted sieve directly in the original surface spectral measure. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem fixed_exceptional_surface_large_sieve {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in exceptionalSpectralBand, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN (1 / 4) I (fun n => conj (a n)) hn0)) ≤
        100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let w : ℝ → ℝ := fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
  have hw : Continuous w := by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he : (∫ r, exceptionalWeightProfile (bandLaplacian hN (1 / 4)) N P r
      ∂scalarMeasure (bandLaplacian hN (1 / 4)) (bandLaplacian_isSelfAdjoint hN (1 / 4))
        (subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) =
      ∫ r in exceptionalSpectralBand, w r ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN (1 / 4) I (fun n => conj (a n)) hn0) :=
    integral_band_scalarMeasure_projection hN (1 / 4) (bandLaplacian_isSelfAdjoint hN (1 / 4))
      exceptionalSpectralBand measurableSet_exceptionalSpectralBand exceptionalSpectralBand_subset_band _ w hw.stronglyMeasurable
  rw [← he]
  exact fixed_exceptional_spectral_large_sieve hN I a hP hn0 hnP

end

end Erdos287.SpectralProbe
