module

public import Erdos287.SpectralProbe.BandMeasure

/-! Actual surface spectral projections restrict the actual scalar surface measure. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000

lemma surfaceSpectralMeasure_eq_resolvent_map {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN u =
      (scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u).map
        (fun r : spectrum ℝ (surfaceResolvent hN) => operatorParameter (r : ℝ)) := by
  rw [surfaceSpectralMeasure, operatorScalarMeasure, realScalarMeasure,
    Measure.map_map operatorParameter_measurable measurable_subtype_coe]
  rfl

theorem surfaceSpectralMeasure_projection {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u) = (surfaceSpectralMeasure hN u).restrict B := by
  rw [surfaceSpectralMeasure_eq_resolvent_map, surfaceSpectralMeasure_eq_resolvent_map,
    surfaceSpectralProjection_eq_resolvent_projection, scalarMeasure_spectralProjection]
  exact (Measure.restrict_map (operatorParameter_measurable.comp measurable_subtype_coe) hB).symm

theorem surfaceSpectralMeasure_projection_ae {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ r ∂surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u), r ∈ B := by
  rw [surfaceSpectralMeasure_projection]
  exact ae_restrict_mem hB

theorem surfaceSpectralMeasure_fixed_projection_ae {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) (hu : surfaceSpectralProjection hN B hB u = u) :
    ∀ᵐ r ∂surfaceSpectralMeasure hN u, r ∈ B := by
  have hh := surfaceSpectralMeasure_projection_ae hN B hB u
  rw [hu] at hh
  exact hh

theorem bandScalarMeasure_fixed_projection_ae {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u)
    (B : Set ℝ) (hB : MeasurableSet B) (hBu : surfaceSpectralProjection hN B hB u = u) :
    ∀ᵐ (r : spectrum ℝ (surfaceBorelCalculus hN (spectralBandMoment T)))
      ∂scalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u, (r : ℝ) ∈ B := by
  have hh : ∀ᵐ r ∂realScalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u, r ∈ B := by
    rw [surface_band_realScalarMeasure hN T u hu hM]
    exact surfaceSpectralMeasure_fixed_projection_ae hN B hB u hBu
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hh

end

end Erdos287.SpectralProbe
