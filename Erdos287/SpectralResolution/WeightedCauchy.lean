module

public import Erdos287.SpectralResolution.CauchySchwarz

/-! Allocation of two different positive spectral weights in the actual bilinear pairing. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_weighted_cauchy (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (s t : C(spectrum ℝ R, ℝ))
    (hs : ∀ r, 0 < s r) (u v : H) {K : ℝ}
    (hpoint : ∀ᵐ r ∂scalarMeasure R hR v, ‖f r‖ ≤ K * s r * t r) :
    ‖inner ℂ u (complexContinuousCalculus R hR f v)‖ ^ 2 ≤
      K ^ 2 * (∫ r, s r ^ 2 ∂scalarMeasure R hR u) * ∫ r, t r ^ 2 ∂scalarMeasure R hR v := by
  let q : C(spectrum ℝ R, ℂ) :=
    ⟨fun r => f r / (s r : ℂ), f.continuous.div (Complex.continuous_ofReal.comp s.continuous)
      (fun r => Complex.ofReal_ne_zero.mpr (hs r).ne')⟩
  have hfactor : f = realComplexProduct s q := by
    ext r
    change f r = (s r : ℂ) * (f r / (s r : ℂ))
    field_simp [Complex.ofReal_ne_zero.mpr (hs r).ne']
  have hmove : inner ℂ u (complexContinuousCalculus R hR f v) =
      inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v) := by
    rw [hfactor, complexContinuousCalculus_real_mul]
    exact ((real_cfcHom_isSelfAdjoint R hR s).isSymmetric u (complexContinuousCalculus R hR q v)).symm
  have hq : ∀ᵐ r ∂scalarMeasure R hR v, ‖q r‖ ^ 2 ≤ K ^ 2 * t r ^ 2 := by
    filter_upwards [hpoint] with r hr
    have hdiv : ‖q r‖ ≤ K * t r := by
      change ‖f r / (s r : ℂ)‖ ≤ K * t r
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hs r).le]
      apply (div_le_iff₀ (hs r)).mpr
      convert hr using 1; ring
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (q r)) hdiv 2
  have hqNorm : ‖complexContinuousCalculus R hR q v‖ ^ 2 ≤
      K ^ 2 * ∫ r, t r ^ 2 ∂scalarMeasure R hR v := by
    rw [complexContinuousCalculus_norm_sq, ← integral_const_mul]
    let F : C(spectrum ℝ R, ℝ) := ⟨fun r => ‖q r‖ ^ 2, q.continuous.norm.pow 2⟩
    exact integral_mono_ae (((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num))
      (((BoundedBorelFunction.ofContinuous t).memLp _).integrable_sq.const_mul _) hq
  have hsNorm : ‖cfcHom hR s u‖ ^ 2 = ∫ r, s r ^ 2 ∂scalarMeasure R hR u :=
    continuousOrbit_norm_sq R hR u s
  rw [hmove]
  have hcs : ‖inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v)‖ ≤
      ‖cfcHom hR s u‖ * ‖complexContinuousCalculus R hR q v‖ := norm_inner_le_norm _ _
  have hcsSq := pow_le_pow_left₀
    (norm_nonneg (inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v))) hcs 2
  rw [mul_pow, hsNorm] at hcsSq
  apply hcsSq.trans
  have hsPos : 0 ≤ ∫ r, s r ^ 2 ∂scalarMeasure R hR u := integral_nonneg (fun r => sq_nonneg (s r))
  have hh := mul_le_mul_of_nonneg_left hqNorm hsPos
  convert hh using 1; ring

end Erdos287.SpectralResolution
