import Erdos287.SpectralProbe.ExceptionalEnvelope
import Erdos287.KuznetsovRadial.BandCoefficientRestriction

/-! The actual exceptional Fourier mass is independent of the enclosing finite spectral band. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option backward.isDefEq.respectTransparency false

lemma bandCoefficientVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandCoefficientVector hN U I a hn0) =
      bandCoefficientVector hN T I a hn0 := by
  simp only [bandCoefficientVector, map_sum, map_smul, bandRadialCoefficient_nested hN hTU]

lemma bandCoefficientVector_surfaceMeasure_restrict {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) :
    (surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0)).restrict B =
      (surfaceSpectralMeasure hN (bandCoefficientVector hN U I a hn0)).restrict B := by
  rw [← bandCoefficientVector_nested hN hTU I a hn0, surfaceSpectralMeasure_projection,
    Measure.restrict_restrict hB, inter_eq_left.mpr hBT]

theorem exceptionalSurfaceMass_band_independent {N : ℕ} (hN : 0 < N)
    {T U : ℝ} (hT : 1 / 4 ≤ T) (hU : 1 / 4 ≤ U) (Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalSurfaceMass hN T Y I a hn0 = exceptionalSurfaceMass hN U Y I a hn0 := by
  wlog hTU : T ≤ U generalizing T U
  · exact (this hU hT (le_of_not_ge hTU)).symm
  unfold exceptionalSurfaceMass
  rw [bandCoefficientVector_surfaceMeasure_restrict hN hTU I (fun n => star (a n)) hn0
    exceptionalSpectralBand measurableSet_exceptionalSpectralBand (exceptionalSpectralBand_subset_window hT)]

theorem exceptionalRealMean_band_independent (L : ℝ) {T U : ℝ}
    (hT : 1 / 4 ≤ T) (hU : 1 / 4 ≤ U) (Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalRealMean L T Y I a hn0 = exceptionalRealMean L U Y I a hn0 := by
  unfold exceptionalRealMean
  apply Finset.sum_congr rfl
  intro N hN
  exact exceptionalSurfaceMass_band_independent _ hT hU Y I a hn0

theorem exceptionalDyadicTwistSup_band_independent (C : ℝ) {T U : ℝ}
    (hT : 1 / 4 ≤ T) (hU : 1 / 4 ≤ U) (Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    exceptionalDyadicTwistSup C T Y I a hn0 = exceptionalDyadicTwistSup C U Y I a hn0 := by
  exact congrArg (fun f : Fin 18 × ℝ → ℝ => sSup (Set.range f))
    (funext (fun p => exceptionalRealMean_band_independent
      ((2 : ℝ) ^ p.1.val * C) hT hU Y I (spectralTwist a p.2) hn0))

end
end Erdos287.SpectralProbe
