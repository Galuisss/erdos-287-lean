import Erdos287.SpectralProbe.ContinuousFixed
import Erdos287.SpectralProbe.RegularWeight

/-! Explicit true surface-measure bounds for arbitrary finite-band regular spectral windows. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma regular_surface_window_integral {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ r, regularSpectralWeight (bandLaplacian hN T) r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T B hB I a hn0)) =
      ∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN T I (fun n => conj (a n)) hn0) :=
  integral_band_scalarMeasure_projection hN T (bandLaplacian_isSelfAdjoint hN T) B hB hBT _
    regularSurfaceWeight regularSurfaceWeight_continuous.stronglyMeasurable

theorem fixed_regular_surface_high_window {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hfreq : ∀ r ∈ B, 10 ≤ Real.sqrt (r - 1 / 4) ∧ |τ - Real.sqrt (r - 1 / 4)| ≤ 1 / 2) :
    (∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) ≤
        1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← regular_surface_window_integral hN T B hB hBT I a hn0]
  exact fixed_continuous_unit_high_large_sieve hN T B hB hBT hBreg I a hP hn0 hnP hτ hfreq

theorem fixed_regular_surface_low_window {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hfreq : ∀ r ∈ B, Real.sqrt (r - 1 / 4) ≤ 10) :
    (∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) ≤
        Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← regular_surface_window_integral hN T B hB hBT I a hn0]
  exact fixed_continuous_low_large_sieve hN T B hB hBT hBreg I a hP hn0 hnP hfreq

end

end Erdos287.SpectralProbe
