module

public import Erdos287.TauCetiPort.Smooth.InverseMoment.BandEnergy

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap KuznetsovRadial TauCetiPort.Smooth

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The full original spectral band, with all cuspidal and noncuspidal vectors retained. -/
def surfaceBandSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc -
    ContinuousLinearMap.id ℂ (Lp ℂ 2 (quotientArea N))).ker

lemma mem_surfaceBandSpace_iff {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    x ∈ surfaceBandSpace hN T ↔
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc x = x := by
  change _ - x = 0 ↔ _
  exact sub_eq_zero

lemma surfaceBandSpace_isClosed {N : ℕ} (hN : 0 < N) (T : ℝ) :
    IsClosed (surfaceBandSpace hN T : Set (Lp ℂ 2 (quotientArea N))) :=
  ContinuousLinearMap.isClosed_ker _

lemma surfaceSpectralProjection_mem_bandSpace {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc x ∈ surfaceBandSpace hN T := by
  apply (mem_surfaceBandSpace_iff hN T _).mpr
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A x)
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T)
      measurableSet_Icc).isIdempotentElem

/-- The actual first spectral moment has the sharp upper form bound on `[0,T]`. -/
lemma surfaceBandMoment_energy_le {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (x : Lp ℂ 2 (quotientArea N)) :
    (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re ≤ T * ‖x‖ ^ 2 := by
  have hM : ‖surfaceBorelCalculus hN (spectralBandMoment T) x‖ ≤ T * ‖x‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs, abs_of_nonneg hT] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) x
  calc
    _ ≤ ‖inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖surfaceBorelCalculus hN (spectralBandMoment T) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (T * ‖x‖) := mul_le_mul_of_nonneg_left hM (norm_nonneg _)
    _ = T * ‖x‖ ^ 2 := by ring

lemma surfaceBandFormLift_energy_le {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (x : surfaceBandSpace hN T) :
    ‖surfaceBandFormLift hN T x.val‖ ^ 2 - ‖x.val‖ ^ 2 ≤ T * ‖x.val‖ ^ 2 := by
  have hfix := (mem_surfaceBandSpace_iff hN T x.val).mp x.property
  simpa only [surfaceBandFormLift_value, hfix] using
    (surfaceBandFormLift_energy hN T x.val).trans_le (surfaceBandMoment_energy_le hN hT x.val)

/-- The only spectral absorption needed below the cusp threshold. -/
lemma surfaceBandFormLift_absorb {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (x : surfaceBandSpace hN T) {C m : ℝ}
    (hcoercive : ‖x.val‖ ^ 2 ≤
      4 * (‖surfaceBandFormLift hN T x.val‖ ^ 2 - ‖x.val‖ ^ 2) + C * m) :
    (1 - 4 * T) * ‖x.val‖ ^ 2 ≤ C * m := by
  have he := surfaceBandFormLift_energy_le hN hT x
  nlinarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
