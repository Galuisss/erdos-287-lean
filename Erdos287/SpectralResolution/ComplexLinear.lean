module

public import Erdos287.SpectralResolution.SpectrumComplex
public import Mathlib.Tactic.Module

/-! True complex scalar linearity of the complexified real continuous calculus. -/

@[expose] public section

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma complexContinuousCalculus_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (z : ℂ) (f : C(spectrum ℝ R, ℂ)) :
    complexContinuousCalculus R hR (z • f) = z • complexContinuousCalculus R hR f := by
  have hre : continuousRealPart (z • f) = z.re • continuousRealPart f - z.im • continuousImaginaryPart f := by
    ext r
    change (z * f r).re = z.re * (f r).re - z.im * (f r).im
    exact Complex.mul_re z (f r)
  have him : continuousImaginaryPart (z • f) = z.im • continuousRealPart f + z.re • continuousImaginaryPart f := by
    ext r
    change (z * f r).im = z.im * (f r).re + z.re * (f r).im
    rw [Complex.mul_im]
    ring
  have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    simpa only [mul_comm] using (Complex.re_add_im z).symm
  simp only [complexContinuousCalculus, hre, him, map_sub, map_add, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [hz]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
  match_scalars <;> ring_nf
  all_goals try rw [Complex.I_sq]
  all_goals simp [sub_eq_add_neg, add_comm]

end Erdos287.SpectralResolution
