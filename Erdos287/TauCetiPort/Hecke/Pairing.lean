/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import Erdos287.TauCetiPort.Hecke.Trace
public import Erdos287.SpectralGap.Hecke.Correspondence

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory Set MaassPoincare SpectralGap
open scoped ComplexConjugate

noncomputable section

attribute [local instance] Fintype.ofFinite

/-- The native original-surface Hecke operator has the actual finite-double-coset pairing. -/
theorem heckeCorrespondence_pairing_sum {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (SpectralGap.Hecke.heckeCorrespondence hN hp v) =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
        ∑' q : EffectiveLevelIndex N (N * p),
          ∫ z in congruenceDomain N,
            surfaceL2Lift v (widthDilation hp • ((q.out : effectiveModular)⁻¹ • z)) *
              conj (surfaceL2Lift u z) := by
  letI : NeZero (N * p) := ⟨(Nat.mul_pos hN hp).ne'⟩
  rw [tsum_fintype]
  let F : CongruenceSurface (N * p) → ℂ := fun q =>
    surfaceL2MeasurableRep v (SpectralGap.Hecke.dilationCover hp q) *
      conj (surfaceL2MeasurableRep u (SpectralGap.Hecke.levelCover (dvd_mul_right N p) q))
  have hF : Integrable F (quotientArea (N * p)) :=
    SpectralGap.Hecke.hecke_pairing_integrable hN hp u v
  have hU : IntegrableOn (fun z => F (surfaceProjection (N * p) z)) (congruenceDomain (N * p)) :=
    (surfaceProjection_measurePreserving (N * p)).integrable_comp hF.aestronglyMeasurable |>.mpr hF
  have hinv (h : effectiveGamma0 (N * p)) (z : UpperHalfPlane) :
      F (surfaceProjection (N * p) (h • z)) = F (surfaceProjection (N * p) z) := by
    rw [surfaceProjection_smul]
  rw [SpectralGap.Hecke.heckeCorrespondence_pairing_integral]
  congr 1
  change (∫ q, F q ∂quotientArea (N * p)) = _
  rw [quotientArea, integral_map
    (show Measurable (surfaceProjection (N * p)) from measurable_quotient_mk'').aemeasurable
      hF.aestronglyMeasurable]
  rw [integral_relative_trace (dvd_mul_right N p) _ hU hinv]
  apply Finset.sum_congr rfl
  intro q _
  apply integral_congr_ae
  filter_upwards [] with z
  change surfaceL2Lift v (widthDilation hp • ((q.out : effectiveModular)⁻¹ • z)) *
    conj (surfaceL2Lift u ((q.out : effectiveModular)⁻¹ • z)) = _
  have hi : surfaceL2Lift u ((q.out : effectiveModular)⁻¹ • z) = surfaceL2Lift u z :=
    surfaceL2Lift_invariant u q.out⁻¹ z
  rw [hi]

end

end Erdos287.TauCetiPort.Hecke
