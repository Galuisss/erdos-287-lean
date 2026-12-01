module

public import Erdos287.SpectralProbe.SurfaceMeasure
public import Erdos287.SpectralProbe.BandProjection

/-! Exact integration on an actual surface subband using its bounded band Laplacian. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem integral_band_scalarMeasure_projection {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T)
    (u : Lp ℂ 2 (quotientArea N)) (w : ℝ → ℝ) (hw : StronglyMeasurable w) :
    (∫ r, w (r : ℝ) ∂scalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM
      (surfaceSpectralProjection hN B hB u)) = ∫ r in B, w r ∂surfaceSpectralMeasure hN u := by
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  let v := surfaceSpectralProjection hN B hB u
  have hband : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v = v := by
    have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
      (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB).symm
    simpa only [inter_eq_right.mpr hBT, mul_apply_eq_comp] using hh
  have hmeasure : realScalarMeasure M hM v = surfaceSpectralMeasure hN v :=
    surface_band_realScalarMeasure hN T v hband hM
  calc
    _ = ∫ r, w r ∂realScalarMeasure M hM v := by
      rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := w) measurable_subtype_coe hw]
    _ = ∫ r, w r ∂surfaceSpectralMeasure hN v := by rw [hmeasure]
    _ = _ := by
      change (∫ r, w r ∂surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u)) = _
      rw [surfaceSpectralMeasure_projection]

end

end Erdos287.SpectralProbe
