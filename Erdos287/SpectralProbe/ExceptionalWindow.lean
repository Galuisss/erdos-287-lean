import Erdos287.SpectralProbe.ContinuousExceptional
import Erdos287.SpectralProbe.BandIntegral

/-! The exceptional weighted sieve for every actual finite band containing the exceptional interval. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000

lemma exceptionalSpectralBand_subset_window {U : ℝ} (hU : 1 / 4 ≤ U) :
    exceptionalSpectralBand ⊆ Icc 0 U := by
  intro r hr
  have hs := exceptionalSpectralBand_subset_band hr
  exact ⟨hs.1, hs.2.trans hU⟩

theorem fixed_exceptional_window_large_sieve {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalWeightProfile (bandLaplacian hN U) N P r
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := subbandCoefficientVector hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0
  let g := scaledProbe (probeHeight N P)
  let A := nativeProbeProfile (operatorCoordinate M) g
  have hu := probeHeight_pos hN hP
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (surfaceSubband_fixed_band hN U exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      (exceptionalSpectralBand_subset_window hU) _) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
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
    subband_project_scaledCombination_eq_native_calculus hN U exceptionalSpectralBand
      measurableSet_exceptionalSpectralBand (exceptionalSpectralBand_subset_window hU) I (fun n => conj (a n))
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
