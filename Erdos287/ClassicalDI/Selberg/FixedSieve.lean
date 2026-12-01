import Erdos287.ClassicalDI.Bessel.ProbeLower
import Erdos287.SpectralProbe.ExceptionalProfile
import Erdos287.SpectralProbe.ContinuousFixed
import Erdos287.SpectralProbe.BandIntegral

/-! The fixed-level exceptional weighted sieve on the genuine surface spectral measure. -/

namespace Erdos287.ClassicalDI.Selberg

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution SpectralProbe
open Erdos287.ClassicalDI.Bessel
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000

def exceptionalSpectralBand : Set ℝ := Icc (3 / 16) (1 / 4)

lemma measurableSet_exceptionalSpectralBand : MeasurableSet exceptionalSpectralBand := measurableSet_Icc

lemma exceptionalSpectralBand_subset_band : exceptionalSpectralBand ⊆ Icc 0 (1 / 4) := by
  intro x hx
  exact ⟨by have h := hx.1; norm_num [exceptionalSpectralBand] at h ⊢; linarith, hx.2⟩

lemma exceptionalSpectralBand_parameter {r : ℝ} (hr : r ∈ exceptionalSpectralBand) :
    0 ≤ Real.sqrt (1 / 4 - r) ∧ Real.sqrt (1 / 4 - r) ≤ 1 / 4 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num, by have h := hr.1; change (3 / 16 : ℝ) ≤ r at h; nlinarith⟩

theorem fixed_exceptional_spectral_large_sieve {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalWeightProfile (bandLaplacian hN (1 / 4)) N P r
      ∂scalarMeasure (bandLaplacian hN (1 / 4)) (bandLaplacian_isSelfAdjoint hN (1 / 4))
        (subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN (1 / 4)
  let hM := bandLaplacian_isSelfAdjoint hN (1 / 4)
  let v := subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0
  let g := scaledProbe (probeHeight N P)
  let A := nativeProbeProfile (operatorCoordinate M) g
  have hu := probeHeight_pos hN hP
  have hmem := bandScalarMeasure_fixed_projection_ae hN (1 / 4) hM v
    (surfaceSubband_fixed_band hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      exceptionalSpectralBand_subset_band _) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
        (surfaceSpectralProjection_idempotent hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand _)
  have hcoercive : (∫ r, exceptionalWeightProfile M N P r ∂scalarMeasure M hM v) ≤
      62500 * ‖complexContinuousCalculus M hM A v‖ ^ 2 := by
    rw [← spectrumComplexBorelCalculus_continuous]
    apply spectrumComplexBorelCalculus_weighted_bound M hM (.ofContinuous A)
      (.ofContinuous (exceptionalWeightProfile M N P))
    filter_upwards [hmem] with r hr
    have hpar := exceptionalSpectralBand_parameter hr
    have hA : A r = (besselAverage (Real.sqrt (1 / 4 - r.val)) (probeHeight N P) : ℂ) :=
      nativeProbeProfile_exceptional (operatorCoordinate M) hr.2 hu
    change (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ 62500 * ‖A r‖ ^ 2
    rw [hA, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Erdos287.ClassicalDI.Bessel.weighted_besselAverage_square hN hP hpar.1 hpar.2
  have hprobe : complexContinuousCalculus M hM A v =
      surfaceSpectralProjection hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand
        (fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP) :=
    subband_project_scaledCombination_eq_native_calculus hN (1 / 4) exceptionalSpectralBand
      measurableSet_exceptionalSpectralBand exceptionalSpectralBand_subset_band I (fun n => conj (a n))
      g (scaledProbe_continuous _) hP hu (fun s hs => scaledProbe_support hu hs) hn0 hnP
  calc
    _ ≤ 62500 * ‖complexContinuousCalculus M hM A v‖ ^ 2 := hcoercive
    _ ≤ 62500 * ‖fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN _ _ _) 2) (by norm_num)
    _ ≤ 62500 * (1600 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := fixedVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

theorem fixed_exceptional_surface_large_sieve {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in exceptionalSpectralBand, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN (1 / 4) I (fun n => conj (a n)) hn0)) ≤
        100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let w : ℝ → ℝ := fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
  have hw : Continuous w := by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he : (∫ r, exceptionalWeightProfile (bandLaplacian hN (1 / 4)) N P r
      ∂scalarMeasure (bandLaplacian hN (1 / 4)) (bandLaplacian_isSelfAdjoint hN (1 / 4))
        (subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) =
      ∫ r in exceptionalSpectralBand, w r ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN (1 / 4) I (fun n => conj (a n)) hn0) :=
    integral_band_scalarMeasure_projection hN (1 / 4) (bandLaplacian_isSelfAdjoint hN (1 / 4))
      exceptionalSpectralBand measurableSet_exceptionalSpectralBand exceptionalSpectralBand_subset_band _ w hw.stronglyMeasurable
  rw [← he]
  exact fixed_exceptional_spectral_large_sieve hN I a hP hn0 hnP


end

end Erdos287.ClassicalDI.Selberg
