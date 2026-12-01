import Erdos287.SpectralProbe.ContinuousRegular

/-! The full regular large sieve expressed directly with the original surface spectral measure. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000

theorem fixed_regular_surface_large_sieve {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 1 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in regularSpectralBand T, 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN (1 / 4 + T ^ 2) I (fun n => conj (a n)) hn0)) ≤
        Real.exp 300000 * (1 + T) ^ 2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let U : ℝ := 1 / 4 + T ^ 2
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let B := regularSpectralBand T
  have hB : MeasurableSet B := measurableSet_regularSpectralBand T
  let u := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let v := subbandCoefficientVector hN U B hB I a hn0
  let w : ℝ → ℝ := fun r => 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
  have hw : Continuous w := by
    unfold w
    apply Continuous.div continuous_const (by fun_prop)
    intro r
    exact (Real.cosh_pos _).ne'
  have he : (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM v) =
      ∫ r in B, w r ∂surfaceSpectralMeasure hN u := by
    calc
      _ = ∫ r, w r ∂realScalarMeasure M hM v := by
        rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := w)
          measurable_subtype_coe hw.stronglyMeasurable]
        rfl
      _ = ∫ r, w r ∂surfaceSpectralMeasure hN v := by
        have hm : realScalarMeasure M hM v = surfaceSpectralMeasure hN v :=
          surface_band_realScalarMeasure hN U v
            (surfaceSubband_fixed_band hN U B hB (regularSpectralBand_subset_band T) _) hM
        rw [hm]
      _ = _ := by
        change (∫ r, w r ∂surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u)) = _
        rw [surfaceSpectralMeasure_projection]
  rw [← he]
  exact fixed_regular_spectral_large_sieve hN hT I a hP hn0 hnP

end

end Erdos287.SpectralProbe
