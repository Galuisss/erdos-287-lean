module

public import Erdos287.SpectralProbe.BandMeasure

/-! Spectral windows of the actual bounded band Laplacian are the original surface windows. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option backward.isDefEq.respectTransparency false

theorem surfaceBand_projection_compression {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB *
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc =
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc * surfaceSpectralProjection hN B hB *
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  let E := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let Q := realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB
  let A := surfaceSpectralProjection hN B hB
  have hE : IsSelfAdjoint E := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
  have hQ : IsSelfAdjoint Q := (realProjection_isStarProjection _ hM B hB).isSelfAdjoint
  have hA : IsSelfAdjoint A := (surfaceSpectralProjection_isStarProjection hN B hB).isSelfAdjoint
  have hTQ : IsSelfAdjoint (E * Q * E) := by
    change star (E * Q * E) = E * Q * E
    simp only [star_mul, hE.star_eq, hQ.star_eq, mul_assoc]
  have hTA : IsSelfAdjoint (E * A * E) := by
    change star (E * A * E) = E * A * E
    simp only [star_mul, hE.star_eq, hA.star_eq, mul_assoc]
  have hmove (S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) (w : Lp ℂ 2 (quotientArea N)) :
      inner ℂ w ((E * S * E) w) = inner ℂ (E w) (S (E w)) :=
    (hE.isSymmetric w (S (E w))).symm
  have hdiag (w : Lp ℂ 2 (quotientArea N)) : inner ℂ w ((E * Q * E) w) = inner ℂ w ((E * A * E) w) := by
    rw [hmove, hmove]
    change inner ℂ (E w) (realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB (E w)) =
      inner ℂ (E w) (surfaceSpectralProjection hN B hB (E w))
    rw [realProjection_inner, surfaceSpectralProjection_inner,
      surface_band_realScalarMeasure hN T (E w) (surface_band_projection_idempotent hN T w) hM]
  have heq : (fun w => (inner ℂ w ((E * Q * E) w)).re) = fun w => (inner ℂ w ((E * A * E) w)).re :=
    funext (fun w => congrArg Complex.re (hdiag w))
  change E * Q * E = E * A * E
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [selfAdjoint_pairing_polarization _ hTQ, selfAdjoint_pairing_polarization _ hTA, heq]

theorem surfaceBand_realProjection_eq {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) :
    realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB u = surfaceSpectralProjection hN B hB u := by
  let E := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let Q := realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB
  let A := surfaceSpectralProjection hN B hB
  have hQcomm : Q u = E (Q u) := by
    have hh := realProjection_commuting (surfaceBorelCalculus hN (spectralBandMoment T)) hM E
      (surfaceBand_commute_projection hN T) B hB u
    rw [hu] at hh
    exact hh
  have hEA : E * A = A * E := by
    calc
      E * A = surfaceSpectralProjection hN (Icc 0 T ∩ B) (measurableSet_Icc.inter hB) :=
        (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB).symm
      _ = A * E := by
        simpa only [inter_comm] using surfaceSpectralProjection_inter hN B (Icc 0 T) hB measurableSet_Icc
  have hAband : E (A u) = A u := by
    have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u) hEA
    change E (A u) = A (E u) at hh
    rw [hu] at hh
    exact hh
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceBand_projection_compression hN T hM B hB)
  change E (Q (E u)) = E (A (E u)) at hh
  rw [hu, ← hQcomm, hAband] at hh
  exact hh

end

end Erdos287.SpectralProbe
