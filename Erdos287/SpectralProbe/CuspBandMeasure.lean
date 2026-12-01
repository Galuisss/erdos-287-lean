module

public import Erdos287.MaassPoincare.CuspTransport.Spectral
public import Erdos287.SpectralProbe.BandMeasure

/-! Invariance of the actual bounded-band scalar measure under a genuine cusp normalizer. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

lemma band_scalarMeasure_unitary (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)))
    (f : Lp ℂ 2 (quotientArea (u * v)))
    (hf : surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 T) measurableSet_Icc f = f) :
    scalarMeasure (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM
      (CuspTransport.unitary w hu f) =
    scalarMeasure (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f := by
  let M := surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)
  apply (MeasurableEmbedding.subtype_coe (spectrum.isCompact M).isClosed.measurableSet).map_injective
  change realScalarMeasure M hM (CuspTransport.unitary w hu f) = realScalarMeasure M hM f
  have hband : surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 T) measurableSet_Icc
      (CuspTransport.unitary w hu f) = CuspTransport.unitary w hu f := by
    rw [CuspTransport.surfaceSpectralProjection_unitary w hu hv, hf]
  rw [surface_band_realScalarMeasure (Nat.mul_pos hu hv) T _ hband hM,
    surface_band_realScalarMeasure (Nat.mul_pos hu hv) T _ hf hM,
    CuspTransport.surfaceSpectralMeasure_unitary w hu hv]

lemma band_scalarMeasure_unitary_symm (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)))
    (f : Lp ℂ 2 (quotientArea (u * v)))
    (hf : surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 T) measurableSet_Icc f = f) :
    scalarMeasure (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM
      ((CuspTransport.unitary w hu).symm f) =
    scalarMeasure (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f := by
  simpa only [CuspTransport.unitary_inverse_apply] using band_scalarMeasure_unitary w.inverse hu hv T hM f hf

end
end Erdos287.SpectralProbe
