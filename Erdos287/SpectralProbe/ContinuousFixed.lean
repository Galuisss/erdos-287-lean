import Erdos287.SpectralProbe.SubbandRegular
import Erdos287.SpectralProbe.ProjectionBounds

/-! Fully actual high and low regular spectral-window sieve bounds. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

def subbandCoefficientVector {N : ℕ} (hN : 0 < N) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)

theorem fixed_continuous_unit_high_large_sieve {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hfreq : ∀ r ∈ B, 10 ≤ Real.sqrt (r - 1 / 4) ∧ |τ - Real.sqrt (r - 1 / 4)| ≤ 1 / 2) :
    (∫ r, regularSpectralWeight (bandLaplacian hN T) r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T B hB I a hn0)) ≤
      1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let v := subbandCoefficientVector hN T B hB I a hn0
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2 := by
    filter_upwards [hmem] with r hr
    exact hfreq r.val hr
  exact continuous_unit_high_large_sieve_of_projection hN (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) v B hB I a hP hn0 hnP hτ hrange
    (subband_high_probe_identity hN T B hB hBT hBreg I (fun n => conj (a n)) hP hn0 hnP τ)

theorem fixed_continuous_low_large_sieve {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hfreq : ∀ r ∈ B, Real.sqrt (r - 1 / 4) ≤ 10) :
    (∫ r, regularSpectralWeight (bandLaplacian hN T) r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T B hB I a hn0)) ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let v := subbandCoefficientVector hN T B hB I a hn0
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v,
      Real.sqrt (r.val - 1 / 4) ≤ 10 := by
    filter_upwards [hmem] with r hr
    exact hfreq r.val hr
  exact continuous_low_large_sieve_of_projection hN (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) v B hB I a hP hn0 hnP hrange
    (subband_low_probe_identity hN T B hB hBT hBreg I (fun n => conj (a n)) hP hn0 hnP)

end

end Erdos287.SpectralProbe
