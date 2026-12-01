module

public import Erdos287.SpectralResolution.SpectrumComplex

/-! Scalar-measure almost-everywhere equality identifies actual complex spectral vectors. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_sub (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : C(spectrum ℝ R, ℂ)) :
    complexContinuousCalculus R hR (f - g) = complexContinuousCalculus R hR f - complexContinuousCalculus R hR g := by
  have hre : continuousRealPart (f - g) = continuousRealPart f - continuousRealPart g := by
    ext t
    exact Complex.sub_re (f t) (g t)
  have him : continuousImaginaryPart (f - g) = continuousImaginaryPart f - continuousImaginaryPart g := by
    ext t
    exact Complex.sub_im (f t) (g t)
  simp only [complexContinuousCalculus, hre, him, map_sub, smul_sub]
  abel

theorem complexContinuousCalculus_congr_ae (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : C(spectrum ℝ R, ℂ)) (u : H)
    (he : f =ᵐ[scalarMeasure R hR u] g) :
    complexContinuousCalculus R hR f u = complexContinuousCalculus R hR g u := by
  have hh : ‖complexContinuousCalculus R hR f u - complexContinuousCalculus R hR g u‖ ^ 2 = 0 := by
    rw [← sub_apply, ← complexContinuousCalculus_sub, complexContinuousCalculus_norm_sq]
    calc
      _ = ∫ _r : spectrum ℝ R, (0 : ℝ) ∂scalarMeasure R hR u := by
        apply integral_congr_ae
        filter_upwards [he] with r hr
        simp only [ContinuousMap.sub_apply, hr, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = 0 := integral_zero _ _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

end Erdos287.SpectralResolution
