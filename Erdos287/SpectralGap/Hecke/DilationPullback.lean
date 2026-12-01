module

public import Erdos287.SpectralGap.Hecke.LevelPullback
public import Erdos287.SpectralGap.Hecke.Fricke

@[expose] public section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma levelPullback_coe_ae {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    levelPullback hNM hM u =ᵐ[quotientArea M] levelRep hNM u :=
  (levelRep_memLp hNM hM u).coeFn_toLp

lemma surfaceL2Lift_levelPullback_ae {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (levelPullback hNM hM u) =ᵐ[volume] surfaceL2Lift u := by
  have hq : surfaceL2MeasurableRep (levelPullback hNM hM u) =ᵐ[quotientArea M] levelRep hNM u := by
    filter_upwards [surfaceL2MeasurableRep_ae (levelPullback hNM hM u),
      levelPullback_coe_ae hNM hM u] with q hq hval
    exact hq.symm.trans hval
  filter_upwards [(surfaceProjection_quasiMeasurePreserving M).ae hq] with z hz
  exact hz

/-- The genuine bounded dilation-cover pullback, obtained from the exact Fricke factorization
of the two actual finite-level orbit surfaces. -/
def dilationPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea (N * p)) :=
  (frickeUnitary (Nat.mul_pos hN hp)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).comp
      (inverseFrickeUnitary hN).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The constructed native Hilbert map is the actual upper-half-plane dilation pullback,
independently of all measurable representative choices. -/
theorem surfaceL2Lift_dilationPullback_ae {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (dilationPullback hN hp u) =ᵐ[volume]
      (fun z => surfaceL2Lift u (widthDilation hp • z)) := by
  let V := inverseFrickeUnitary hN u
  let L := levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) V
  have h1 := surfaceL2Lift_frickeUnitary_ae (Nat.mul_pos hN hp) L
  have h2 := ((frickeData (N * p)).measurePreserving (Nat.mul_pos hN hp)).quasiMeasurePreserving.ae
    (surfaceL2Lift_levelPullback_ae (dvd_mul_right N p) (Nat.mul_pos hN hp) V)
  have h3 := ((frickeData (N * p)).measurePreserving (Nat.mul_pos hN hp)).quasiMeasurePreserving.ae
    (surfaceL2Lift_inverseFrickeUnitary_ae hN u)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  change surfaceL2Lift (dilationPullback hN hp u) z = _ at hz1
  rw [hz1, hz2, hz3, inverse_fricke_fricke_smul hN hp z]

def dilationRep {N p : ℕ} (hp : 0 < p) (u : Lp ℂ 2 (quotientArea N)) : CongruenceSurface (N * p) → ℂ :=
  fun q => surfaceL2MeasurableRep u (dilationCover hp q)

lemma dilationRep_measurable {N p : ℕ} (hp : 0 < p) (u : Lp ℂ 2 (quotientArea N)) :
    Measurable (dilationRep hp u) :=
  (surfaceL2MeasurableRep_measurable u).comp (dilationCover_measurable hp)

/-- Exact quotient-level identification with pullback along the actual dilation degeneracy map. -/
theorem dilationPullback_coe_ae {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    dilationPullback hN hp u =ᵐ[quotientArea (N * p)] dilationRep hp u := by
  have hq : surfaceL2MeasurableRep (dilationPullback hN hp u) =ᵐ[quotientArea (N * p)]
      dilationRep hp u := by
    change ∀ᵐ q ∂quotientArea (N * p), surfaceL2MeasurableRep (dilationPullback hN hp u) q = dilationRep hp u q
    apply (ae_map_iff (show Measurable (surfaceProjection (N * p)) from measurable_quotient_mk'').aemeasurable
      (measurableSet_eq_fun (surfaceL2MeasurableRep_measurable (dilationPullback hN hp u))
        (dilationRep_measurable hp u))).mpr
    exact ae_restrict_of_ae (surfaceL2Lift_dilationPullback_ae hN hp u)
  exact (surfaceL2MeasurableRep_ae (dilationPullback hN hp u)).trans hq

lemma dilationPullback_norm_sq_le {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖dilationPullback hN hp u‖ ^ 2 ≤ (Nat.card (CongruenceCoset (N * p)) : ℝ) * ‖u‖ ^ 2 := by
  change ‖frickeUnitary (Nat.mul_pos hN hp)
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) (inverseFrickeUnitary hN u))‖ ^ 2 ≤ _
  rw [(frickeUnitary (Nat.mul_pos hN hp)).norm_map]
  have hh := levelLpValue_norm_sq_le (dvd_mul_right N p) (Nat.mul_pos hN hp) (inverseFrickeUnitary hN u)
  change ‖levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp) (inverseFrickeUnitary hN u)‖ ^ 2 ≤ _ at hh
  rw [(inverseFrickeUnitary hN).norm_map] at hh
  exact hh

end

end Erdos287.SpectralGap.Hecke
