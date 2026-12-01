import Erdos287.TauCetiPort.Smooth.InverseMoment.BandEnergy
import Erdos287.TauCetiPort.Smooth.InverseMoment.MultiplierEnergy
import Erdos287.TauCetiPort.Smooth.ZeroEigenvalue.RadialAtoms
import Erdos287.SpectralProbe.ExceptionalProfile
import Erdos287.SpectralGap.FullCoefficients

noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PoincareBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma bandLaplacian_spectrum_le_quarter {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) :
    ∀ t ∈ spectrum ℝ (bandLaplacian hN T), t ≤ 1 / 4 := by
  have hnorm : ‖bandLaplacian hN T‖ ≤ T := by
    apply ContinuousLinearMap.opNorm_le_bound _ hT
    intro x
    simpa only [bandLaplacian, spectralBandMoment, Real.coe_nnabs, abs_of_nonneg hT] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) x
  intro t ht
  rcases subsingleton_or_nontrivial (Lp ℂ 2 (quotientArea N)) with hH | hH
  · letI := hH
    simpa only [spectrum.of_subsingleton, Set.mem_empty_iff_false] using ht
  · letI := hH
    exact (le_abs_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (hnorm.trans hTq))

/-- The fixed positive compact-height probe has a strictly positive real profile throughout
any original complementary spectral band. -/
lemma nativeProbeProfile_smallBand_pos {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (t : spectrum ℝ (bandLaplacian hN T)) :
    0 < continuousRealPart
      (nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) (scaledProbe (1 / 100))) t := by
  change 0 < (nativeProbeProfile _ _ t).re
  rw [nativeProbeProfile_exceptional _
    (bandLaplacian_spectrum_le_quarter hN hT hTq t t.prop) (by norm_num : (0 : ℝ) < 1 / 100),
    Complex.ofReal_re]
  exact SpectralGap.besselAverage_pos_all _ (by norm_num)

/-- The actual radial coefficient on every small original band is a bounded real continuous
spectral multiplier of its original projected fixed Fourier probe. -/
theorem bandRadialCoefficient_eq_inverseProfile {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (n : ℤ) (hn : n ≠ 0) :
    ∃ q : C(spectrum ℝ (bandLaplacian hN T), ℝ),
      bandRadialCoefficient hN T n hn =
        cfcHom (bandLaplacian_isSelfAdjoint hN T) q
          (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (singleVector hN n hn)) := by
  let M := bandLaplacian hN T
  let hM := bandLaplacian_isSelfAdjoint hN T
  let f := nativeProbeProfile (operatorCoordinate M) (scaledProbe (1 / 100))
  let a := continuousRealPart f
  have ha (t : spectrum ℝ M) : 0 < a t := nativeProbeProfile_smallBand_pos hN hT hTq t
  let q : C(spectrum ℝ M, ℝ) := ⟨fun t => (a t)⁻¹,
    a.continuous.inv₀ (fun t => (ha t).ne')⟩
  have him : continuousImaginaryPart f = 0 := by
    ext t
    change (nativeProbeProfile _ _ t).im = 0
    rw [nativeProbeProfile_exceptional _
      (bandLaplacian_spectrum_le_quarter hN hT hTq t t.prop) (by norm_num : (0 : ℝ) < 1 / 100)]
    exact Complex.ofReal_im _
  have hf : complexContinuousCalculus M hM f = cfcHom hM a := by
    simp only [complexContinuousCalculus, him, map_zero, smul_zero, add_zero]
    rfl
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hp := band_project_scaledPoincare_eq_native_calculus hN T n hn
    (scaledProbe_continuous (1 / 100)) (by norm_num : (0 : ℝ) < 1 / 100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100) hm)
    (fun y hy => sqrtProfile_heightSupport hm
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (singleVector hN n hn) =
    complexContinuousCalculus M hM f (bandRadialCoefficient hN T n hn) at hp
  rw [hf] at hp
  have hqa : q * a = 1 := by
    ext t
    exact inv_mul_cancel₀ (ha t).ne'
  refine ⟨q, ?_⟩
  rw [hp]
  change _ = (cfcHom hM q * cfcHom hM a) _
  rw [← map_mul, hqa, map_one]
  rfl

/-- Every actual nonzero radial coefficient on the full complementary band is energy-dual
for the original bounded-band Laplacian. -/
theorem exists_smallBandRadialCoefficient_energy_bound {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (n : ℤ) (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lp ℂ 2 (quotientArea N),
      ‖inner ℂ x (bandRadialCoefficient hN T n hn)‖ ^ 2 ≤
        C * (inner ℂ x (bandLaplacian hN T x)).re := by
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  obtain ⟨C, hC, hc⟩ := exists_band_poincare_energy_bound hN hn
    (sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) _)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100) hm)
    (div_le_div_of_nonneg_right (by norm_num : (1 / 100 : ℝ) ≤ 2 * (1 / 100)) hm.le)
    (fun y hy => sqrtProfile_heightSupport hm
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)
  obtain ⟨q, hq⟩ := bandRadialCoefficient_eq_inverseProfile hN hT hTq n hn
  refine ⟨C * ‖q‖ ^ 2, mul_nonneg hC (sq_nonneg _), fun x => ?_⟩
  rw [hq]
  exact energy_dual_real_multiplier (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) (surfaceBandMoment_spectrum_nonneg hN T)
    _ C hC (hc T) q x

/-- The genuine small-band radial coefficient has a finite inverse spectral moment at zero. -/
theorem smallBandRadialCoefficient_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : ℝ => t⁻¹)
      (realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn)) := by
  obtain ⟨C, hC, hc⟩ := exists_smallBandRadialCoefficient_energy_bound hN hT hTq n hn
  exact (inverse_moment_realScalarMeasure_of_energy_bound
    (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) _
    (surfaceBandMoment_spectrum_nonneg hN T)
    (bandRadialCoefficient_zero_realScalarMeasure hN T n hn) C hC hc).1

end Erdos287.TauCetiPort.Smooth
