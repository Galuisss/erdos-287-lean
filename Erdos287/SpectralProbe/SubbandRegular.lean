import Erdos287.SpectralProbe.SubbandNative

/-! Fully identified high and low regular probe vectors on actual surface spectral windows. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

theorem subband_high_probe_identity {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (τ : ℝ) :
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (highAverageProfile (bandLaplacian hN T) τ)
      (surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)) =
        surfaceSpectralProjection hN B hB (chirpedVector hN I a P hP hn0 hnP τ) := by
  let v := surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have he : nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) (chirpedProbe τ (1 / 1000)) =ᵐ[
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v]
      highAverageProfile (bandLaplacian hN T) τ := by
    filter_upwards [hmem] with r hr
    exact nativeProbeProfile_high_regular _ τ (hBreg hr)
  rw [← complexContinuousCalculus_congr_ae _ _ _ _ v he]
  exact subband_project_scaledCombination_eq_native_calculus hN T B hB hBT I a
    (chirpedProbe τ (1 / 1000)) (chirpedProbe_continuous τ (by norm_num)) hP
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (fun s hs => chirpedProbe_support τ (by norm_num : (0 : ℝ) < 1 / 1000) hs) hn0 hnP

theorem subband_low_probe_identity {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (lowAverageProfile (bandLaplacian hN T))
      (surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)) =
        surfaceSpectralProjection hN B hB (lowVector hN I a P hP hn0 hnP) := by
  let v := surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have he : nativeProbeProfile (operatorCoordinate (bandLaplacian hN T)) (scaledProbe 10000) =ᵐ[
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v]
      lowAverageProfile (bandLaplacian hN T) := by
    filter_upwards [hmem] with r hr
    exact nativeProbeProfile_low_regular _ (hBreg hr)
  rw [← complexContinuousCalculus_congr_ae _ _ _ _ v he]
  exact subband_project_scaledCombination_eq_native_calculus hN T B hB hBT I a
    (scaledProbe 10000) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ) < 10000)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hn0 hnP

end

end Erdos287.SpectralProbe
