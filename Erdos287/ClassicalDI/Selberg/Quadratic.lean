import Erdos287.SpectralResolution.MatrixDominatedLimit

namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma polarized_integral_self (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℝ) (u : H) :
    polarizedValue (fun w => ∫ t, F t ∂scalarMeasure M hM w) u u =
      ((∫ t, F t ∂scalarMeasure M hM u : ℝ) : ℂ) := by
  have hs (a : ℂ) : (∫ t, F t ∂scalarMeasure M hM (a • u)) =
      ‖a‖^2 * ∫ t, F t ∂scalarMeasure M hM u := by
    rw [scalarMeasure_smul, integral_smul_nnreal_measure]
    rfl
  have h₁ : u+u = (2 : ℂ) • u := by module
  have h₂ : u-u = (0 : ℂ) • u := by simp
  have h₃ : u+Complex.I • u = (1+Complex.I) • u := by module
  have h₄ : u-Complex.I • u = (1-Complex.I) • u := by module
  simp only [polarizedValue, h₁, h₂, h₃, h₄]
  rw [hs, hs, hs, hs]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num

lemma spectrumMatrixSpectralIntegral_self_re (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℂ) (u : H) :
    (spectrumMatrixSpectralIntegral M hM F u u).re = ∫ t, (F t).re ∂scalarMeasure M hM u := by
  simp only [spectrumMatrixSpectralIntegral, polarized_integral_self,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

end
end Erdos287.ClassicalDI.Selberg
