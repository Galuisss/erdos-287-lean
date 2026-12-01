module

public import Erdos287.SpectralResolution.ContinuousCongruence

/-! Actual spectral cutoffs commute with continuous complex spectral multipliers. -/

@[expose] public section

noncomputable section

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectralProjection_complexContinuousCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (f : C(spectrum ℝ R, ℂ)) (u : H) :
    spectralProjection R hR s hs (complexContinuousCalculus R hR f u) =
      complexContinuousCalculus R hR f (spectralProjection R hR s hs u) := by
  have hcomm (g : C(spectrum ℝ R, ℝ)) :
      spectralProjection R hR s hs (cfcHom hR g u) = cfcHom hR g (spectralProjection R hR s hs u) := by
    have hh := boundedBorelCalculus_cfc_apply R hR (.indicator s hs) g u
    rwa [boundedBorelCalculus_indicator] at hh
  simp only [complexContinuousCalculus, add_apply, smul_apply, map_add, map_smul, hcomm]

theorem realProjection_complexContinuousCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) (f : C(spectrum ℝ R, ℂ)) (u : H) :
    realProjection R hR B hB (complexContinuousCalculus R hR f u) =
      complexContinuousCalculus R hR f (realProjection R hR B hB u) :=
  spectralProjection_complexContinuousCalculus R hR _ _ f u

end Erdos287.SpectralResolution
