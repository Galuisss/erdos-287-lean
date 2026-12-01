import Erdos287.ClassicalDI.Selberg.Gap
import Erdos287.ClassicalDI.IntervalMean.Basic

/-! Selberg support of the original Fourier columns. -/

namespace Erdos287.ClassicalDI.IntervalMean
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

theorem bandCoefficientVector_bad_projection_zero {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandCoefficientVector hN U I a hn0)=0 :=
  Selberg.surface_badBand_projection_eq_zero hN _

theorem bandCoefficientVector_surface_support {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ᵐ e ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I a hn0), e∈Icc (3/16) U :=
  Selberg.bandCoefficientVector_surface_selberg_support hN U I a hn0

theorem bandCoefficientVector_scalar_support {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ᵐ e : spectrum ℝ (bandLaplacian hN U) ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        (e : ℝ)∈Icc (3/16) U :=
  Selberg.bandCoefficientVector_selberg_support hN U I a hn0

end
end Erdos287.ClassicalDI.IntervalMean
