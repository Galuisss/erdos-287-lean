module

public import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.CorePairings
public import Erdos287.SpectralGap.BoundedSpectralFinite
public import Erdos287.KuznetsovRadial.RadialODE
public import Erdos287.SpectralResolution.InverseMoment
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralGap

set_option backward.isDefEq.respectTransparency false

/-- The actual bounded-band form lift has exactly the original first-moment energy. -/
lemma surfaceBandFormLift_energy {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceBandFormLift hN T x‖ ^ 2 -
      ‖(surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T x)‖ ^ 2 =
      (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re := by
  let D := surfaceEnergyEmbedding hN
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  let v := surfaceBandFormLift hN T x
  have hv : D.j v = P x := surfaceBandFormLift_value hN T x
  have hi := D.j.adjoint_inner_left v (M x + P x)
  change inner ℂ v v = inner ℂ (M x + P x) (D.j v) at hi
  rw [hv, inner_add_left] at hi
  have hp := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T)
    measurableSet_Icc).isSelfAdjoint.isSymmetric x (M x)
  change inner ℂ (P x) (M x) = inner ℂ x (P (M x)) at hp
  rw [show P (M x) = M x from surface_band_firstMoment_projection hN T x] at hp
  have hr : (inner ℂ (M x) (P x)).re = (inner ℂ x (M x)).re := by
    rw [show (inner ℂ (M x) (P x)).re = (inner ℂ (P x) (M x)).re from
      (by simpa only [RCLike.re_eq_complex_re] using (inner_re_symm (𝕜 := ℂ) (M x) (P x))), hp]
  change ‖v‖ ^ 2 - ‖D.j v‖ ^ 2 = _
  rw [hv, norm_sq_eq_re_inner (𝕜 := ℂ) v,
    norm_sq_eq_re_inner (𝕜 := ℂ) (P x), hi, RCLike.re_eq_complex_re, Complex.add_re, hr]
  ring

lemma surfaceBandMoment_energy_nonneg {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    0 ≤ (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re := by
  rw [← surfaceBandFormLift_energy]
  have h := (surfaceEnergyEmbedding hN).norm_le (surfaceBandFormLift hN T x)
  nlinarith [norm_nonneg ((surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T x)),
    norm_nonneg (surfaceBandFormLift hN T x)]

lemma surfaceBandMoment_spectrum_nonneg {N : ℕ} (hN : 0 < N) (T : ℝ) :
    ∀ t ∈ spectrum ℝ (surfaceBorelCalculus hN (spectralBandMoment T)), 0 ≤ t := by
  have hp : (surfaceBorelCalculus hN (spectralBandMoment T)).IsPositive := by
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨boundedBorelCalculus_isSelfAdjoint _ _ _, fun x => ?_⟩
    change 0 ≤ RCLike.re (inner ℂ (surfaceBorelCalculus hN (spectralBandMoment T) x) x)
    rw [RCLike.re_eq_complex_re]
    rw [show (inner ℂ (surfaceBorelCalculus hN (spectralBandMoment T) x) x).re =
      (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re from (by simpa only [RCLike.re_eq_complex_re] using (inner_re_symm (𝕜 := ℂ) (surfaceBorelCalculus hN (spectralBandMoment T) x) x))]
    exact surfaceBandMoment_energy_nonneg hN T x
  exact SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts

/-- The nonzero Fourier probe retains its true form-dual bound after any original band cut. -/
theorem exists_band_poincare_energy_bound {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T (x : Lp ℂ 2 (quotientArea N)),
      ‖inner ℂ x (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (poincareL2 hN n hφ hb hcut))‖ ^ 2 ≤
      C * (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re := by
  obtain ⟨C, hC, hc⟩ := exists_form_poincare_pairing_bound hN hn hφ hb hbB hcut
  refine ⟨C, hC, fun T x => ?_⟩
  have h := hc (surfaceBandFormLift hN T x)
  rw [surfaceBandFormLift_energy, surfaceBandFormLift_value] at h
  have hp := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T)
    measurableSet_Icc).isSelfAdjoint.isSymmetric x (poincareL2 hN n hφ hb hcut)
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc x) _ = _ at hp
  rwa [hp] at h

end Erdos287.TauCetiPort.Smooth
