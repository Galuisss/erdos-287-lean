module

public import Erdos287.SpectralResolution.SpectrumComplex

/-! Absolute spectral weights in the genuine complex functional-calculus Cauchy–Schwarz bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.SpectralResolution

def normalizedSquareRoot (z : ℂ) : ℂ := z / (Real.sqrt ‖z‖ : ℂ)

lemma normalizedSquareRoot_zero : normalizedSquareRoot 0 = 0 := by simp [normalizedSquareRoot]

lemma norm_normalizedSquareRoot (z : ℂ) : ‖normalizedSquareRoot z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp only [hz, normalizedSquareRoot_zero, norm_zero, Real.sqrt_zero]
  · have hs : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
    rw [normalizedSquareRoot, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
      div_eq_iff hs.ne']
    simpa only [pow_two] using (Real.sq_sqrt (norm_nonneg z)).symm

lemma normalizedSquareRoot_continuous : Continuous normalizedSquareRoot := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto normalizedSquareRoot (𝓝 0) (𝓝 (normalizedSquareRoot 0))
    rw [normalizedSquareRoot_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_normalizedSquareRoot]
    have hh := (Real.continuous_sqrt.comp (continuous_norm : Continuous (fun z : ℂ => ‖z‖))).tendsto (0 : ℂ)
    change Tendsto (fun z : ℂ => Real.sqrt ‖z‖) (𝓝 (0 : ℂ)) (𝓝 (Real.sqrt ‖(0 : ℂ)‖)) at hh
    rw [norm_zero, Real.sqrt_zero] at hh
    exact hh
  · have hs : (Real.sqrt ‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)))
    exact continuousAt_id.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).continuousAt hs

lemma sqrt_norm_mul_normalizedSquareRoot (z : ℂ) :
    (Real.sqrt ‖z‖ : ℂ) * normalizedSquareRoot z = z := by
  by_cases hz : z = 0
  · simp only [hz, normalizedSquareRoot_zero, mul_zero]
  · have hs : (Real.sqrt ‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)))
    unfold normalizedSquareRoot
    field_simp

def realComplexProduct {K : Type*} [TopologicalSpace K] (s : C(K, ℝ)) (f : C(K, ℂ)) : C(K, ℂ) :=
  ⟨fun t => (s t : ℂ) * f t, (Complex.continuous_ofReal.comp s.continuous).mul f.continuous⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_real_mul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : C(spectrum ℝ R, ℝ)) (f : C(spectrum ℝ R, ℂ)) :
    complexContinuousCalculus R hR (realComplexProduct s f) =
      cfcHom hR s * complexContinuousCalculus R hR f := by
  have hre : continuousRealPart (realComplexProduct s f) = s * continuousRealPart f := by
    ext t
    simp only [continuousRealPart, realComplexProduct, ContinuousMap.coe_mk, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ContinuousMap.mul_apply]
  have him : continuousImaginaryPart (realComplexProduct s f) = s * continuousImaginaryPart f := by
    ext t
    simp only [continuousImaginaryPart, realComplexProduct, ContinuousMap.coe_mk, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ContinuousMap.mul_apply]
  simp only [complexContinuousCalculus, hre, him, map_mul, mul_add, mul_smul_comm]

theorem complexContinuousCalculus_cauchy_schwarz (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (u v : H) :
    ‖inner ℂ u (complexContinuousCalculus R hR f v)‖ ^ 2 ≤
      (∫ t, ‖f t‖ ∂scalarMeasure R hR u) * ∫ t, ‖f t‖ ∂scalarMeasure R hR v := by
  let s : C(spectrum ℝ R, ℝ) := ⟨fun t => Real.sqrt ‖f t‖, Real.continuous_sqrt.comp f.continuous.norm⟩
  let q : C(spectrum ℝ R, ℂ) := ⟨fun t => normalizedSquareRoot (f t), normalizedSquareRoot_continuous.comp f.continuous⟩
  have hfactor : f = realComplexProduct s q := by
    ext t
    exact (sqrt_norm_mul_normalizedSquareRoot (f t)).symm
  have hmove : inner ℂ u (complexContinuousCalculus R hR f v) =
      inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v) := by
    rw [hfactor, complexContinuousCalculus_real_mul]
    exact ((real_cfcHom_isSelfAdjoint R hR s).isSymmetric u (complexContinuousCalculus R hR q v)).symm
  have hsnorm : ‖cfcHom hR s u‖ ^ 2 = ∫ t, ‖f t‖ ∂scalarMeasure R hR u := by
    have hh := continuousOrbit_norm_sq R hR u s
    change ‖cfcHom hR s u‖ ^ 2 = ∫ t, s t ^ 2 ∂scalarMeasure R hR u at hh
    rw [hh]
    apply integral_congr_ae
    filter_upwards [] with t
    exact Real.sq_sqrt (norm_nonneg (f t))
  have hqnorm : ‖complexContinuousCalculus R hR q v‖ ^ 2 = ∫ t, ‖f t‖ ∂scalarMeasure R hR v := by
    rw [complexContinuousCalculus_norm_sq]
    apply integral_congr_ae
    filter_upwards [] with t
    change ‖normalizedSquareRoot (f t)‖ ^ 2 = ‖f t‖
    rw [norm_normalizedSquareRoot, Real.sq_sqrt (norm_nonneg _)]
  rw [hmove]
  have hcs : ‖inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v)‖ ≤
      ‖cfcHom hR s u‖ * ‖complexContinuousCalculus R hR q v‖ := norm_inner_le_norm _ _
  have hh := pow_le_pow_left₀ (norm_nonneg (inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v))) hcs 2
  simpa only [mul_pow, hsnorm, hqnorm] using hh

end Erdos287.SpectralResolution
