module

public import Erdos287.SpectralResolution.SpectrumComplex

/-! The exact real quadratic form of the actual complex continuous calculus. -/

@[expose] public section

namespace Erdos287.SpectralResolution

open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexContinuousCalculus_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (u : H) :
    (inner ℂ u (complexContinuousCalculus R hR f u)).re = ∫ r, (f r).re ∂scalarMeasure R hR u := by
  have him := (real_cfcHom_isSelfAdjoint R hR (continuousImaginaryPart f)).isSymmetric.im_inner_self_apply u
  have hre := integral_scalarMeasure R hR u (continuousRealPart f)
  simp only [complexContinuousCalculus, add_apply, smul_apply, inner_add_right, inner_smul_right,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, him, sub_zero]
  have himRight : (inner ℂ u (cfcHom hR (continuousImaginaryPart f) u)).im = 0 := him
  rw [himRight, sub_self, add_zero]
  exact hre.symm

end Erdos287.SpectralResolution
