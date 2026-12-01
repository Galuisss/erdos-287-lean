import Erdos287.SpectralProbe.ExceptionalProfile
import Erdos287.SpectralProbe.ContinuousFixed

/-! The fixed-level exceptional weighted sieve on the genuine surface spectral measure. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000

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
    exact weighted_besselAverage_square hN hP hpar.1 hpar.2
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

end

end Erdos287.SpectralProbe
