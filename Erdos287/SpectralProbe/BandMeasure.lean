module

public import Erdos287.SpectralResolution.BorelMeasure
public import Erdos287.SpectralResolution.Restriction
public import Erdos287.KuznetsovRadial.BandSupport
public import Erdos287.SpectralProbe.BandRestriction

/-! The bounded actual band Laplacian and the original surface have the same spectral measure
on their genuine common band. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

lemma scalarMeasure_fixed_projection_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H)
    (hu : spectralProjection R hR s hs u = u) : ∀ᵐ r ∂scalarMeasure R hR u, r ∈ s := by
  have hh := scalarMeasure_spectralProjection_ae_mem R hR s hs u
  rw [hu] at hh
  exact hh

lemma surfaceSpectralProjection_eq_resolvent_projection {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB =
      spectralProjection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
        {r | operatorParameter (r : ℝ) ∈ B}
        (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) := rfl

lemma resolventScalarMeasure_band_ae {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) :
    ∀ᵐ (r : spectrum ℝ (surfaceResolvent hN)) ∂scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u,
      operatorParameter (r : ℝ) ∈ Icc 0 T := by
  apply scalarMeasure_fixed_projection_ae (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
      (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) u
  exact hu

theorem surface_band_realScalarMeasure {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T))) :
    realScalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u = surfaceSpectralMeasure hN u := by
  have hpush : realScalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u =
      (scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u).map
        (fun r : spectrum ℝ (surfaceResolvent hN) => spectralBandMoment T (operatorParameter (r : ℝ))) :=
    realScalarMeasure_boundedBorelCalculus (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
      ((surfaceParameterFunction (spectralBandMoment T)).restrictSpectrum (surfaceResolvent hN)) u
  have hsurf : surfaceSpectralMeasure hN u =
      (scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u).map
        (fun r : spectrum ℝ (surfaceResolvent hN) => operatorParameter (r : ℝ)) := by
    rw [surfaceSpectralMeasure, operatorScalarMeasure, realScalarMeasure,
      Measure.map_map operatorParameter_measurable measurable_subtype_coe]
    rfl
  rw [hpush, hsurf]
  apply Measure.map_congr
  filter_upwards [resolventScalarMeasure_band_ae hN T u hu] with r hr
  change (Icc 0 T).indicator (fun t : ℝ => t) (operatorParameter (r : ℝ)) = operatorParameter (r : ℝ)
  exact Set.indicator_of_mem hr _

lemma surfaceBand_commute_projection {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (surfaceBorelCalculus hN (spectralBandMoment T))
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc) := by
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  have hM : IsSelfAdjoint M := boundedBorelCalculus_isSelfAdjoint _ _ _
  have hP : IsSelfAdjoint P := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
  have hPM : P * M = M := by
    apply ContinuousLinearMap.ext
    intro u
    exact surface_band_firstMoment_projection hN T u
  have hMP := congrArg star hPM
  simp only [star_mul, hM.star_eq, hP.star_eq] at hMP
  exact hMP.trans hPM.symm

end

end Erdos287.SpectralProbe
