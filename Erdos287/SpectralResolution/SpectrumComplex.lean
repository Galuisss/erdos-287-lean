module

public import Erdos287.SpectralResolution.ComplexNorm

/-! Complex spectral multipliers on the actual compact real spectrum. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

namespace ComplexBoundedBorelFunction

def ofContinuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : C(K, ℂ)) : ComplexBoundedBorelFunction K where
  toFun := f
  measurable := f.continuous.measurable
  bound := ‖f‖₊
  norm_le := f.norm_coe_le_norm

end ComplexBoundedBorelFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedBorelCalculus_congr (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (he : ∀ t, f t = g t) :
    boundedBorelCalculus R hR f = boundedBorelCalculus R hR g := by
  ext u
  change cyclicIsometry R hR u ((f.memLp _).toLp f) = cyclicIsometry R hR u ((g.memLp _).toLp g)
  congr 1
  apply Lp.ext
  filter_upwards [(f.memLp (scalarMeasure R hR u)).coeFn_toLp,
    (g.memLp (scalarMeasure R hR u)).coeFn_toLp] with t hf hg
  rw [hf, hg, he]

def spectrumComplexBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction (spectrum ℝ R)) : H →L[ℂ] H :=
  boundedBorelCalculus R hR f.re + Complex.I • boundedBorelCalculus R hR f.im

theorem spectrumComplexBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction (spectrum ℝ R)) (u : H) :
    ‖spectrumComplexBorelCalculus R hR f u‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂scalarMeasure R hR u := by
  let F := boundedBorelCalculus R hR f.re
  let G := boundedBorelCalculus R hR f.im
  have hF : IsSelfAdjoint F := boundedBorelCalculus_isSelfAdjoint R hR _
  have hFG : (inner ℂ (F u) (G u)).im = 0 := by
    have hh : inner ℂ (F u) (G u) = inner ℂ u (F (G u)) := hF.isSymmetric u (G u)
    rw [hh]
    change (inner ℂ u ((F * G) u)).im = 0
    rw [show F * G = boundedBorelCalculus R hR (f.re.mul f.im) from
      (boundedBorelCalculus_mul R hR f.re f.im).symm]
    exact (boundedBorelCalculus_isSelfAdjoint R hR _).isSymmetric.im_inner_self_apply u
  have hnorm : ‖spectrumComplexBorelCalculus R hR f u‖ ^ 2 = ‖F u‖ ^ 2 + ‖G u‖ ^ 2 := by
    change ‖F u + Complex.I • G u‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, hFG,
      sub_zero, mul_zero, add_zero]
  rw [hnorm, boundedBorelCalculus_norm_sq, boundedBorelCalculus_norm_sq,
    ← integral_add (f.re.memLp _).integrable_sq (f.im.memLp _).integrable_sq]
  apply integral_congr_ae
  filter_upwards [] with t
  change (f t).re ^ 2 + (f t).im ^ 2 = ‖f t‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem spectrumComplexBorelCalculus_weighted_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction (spectrum ℝ R)) (w : BoundedBorelFunction (spectrum ℝ R))
    (u : H) {C : ℝ} (hpoint : ∀ᵐ t ∂scalarMeasure R hR u, w t ≤ C * ‖f t‖ ^ 2) :
    (∫ t, w t ∂scalarMeasure R hR u) ≤ C * ‖spectrumComplexBorelCalculus R hR f u‖ ^ 2 := by
  rw [spectrumComplexBorelCalculus_norm_sq, ← integral_const_mul]
  have hfn : Integrable (fun t => ‖f t‖ ^ 2) (scalarMeasure R hR u) := by
    have hre := (f.re.memLp (scalarMeasure R hR u)).integrable_sq
    have him := (f.im.memLp (scalarMeasure R hR u)).integrable_sq
    convert hre.add him using 1
    funext t
    change ‖f t‖ ^ 2 = (f t).re ^ 2 + (f t).im ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  exact integral_mono_ae ((w.memLp _).integrable (by norm_num)) (hfn.const_mul C) hpoint

def continuousRealPart {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) : C(K, ℝ) :=
  ⟨fun t => (f t).re, Complex.continuous_re.comp f.continuous⟩

def continuousImaginaryPart {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) : C(K, ℝ) :=
  ⟨fun t => (f t).im, Complex.continuous_im.comp f.continuous⟩

def complexContinuousCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) : H →L[ℂ] H :=
  cfcHom hR (continuousRealPart f) + Complex.I • cfcHom hR (continuousImaginaryPart f)

lemma spectrumComplexBorelCalculus_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) :
    spectrumComplexBorelCalculus R hR (.ofContinuous f) = complexContinuousCalculus R hR f := by
  have hre : boundedBorelCalculus R hR (ComplexBoundedBorelFunction.ofContinuous f).re =
      cfcHom hR (continuousRealPart f) := by
    rw [← boundedBorelCalculus_continuous]
    exact boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  have him : boundedBorelCalculus R hR (ComplexBoundedBorelFunction.ofContinuous f).im =
      cfcHom hR (continuousImaginaryPart f) := by
    rw [← boundedBorelCalculus_continuous]
    exact boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  simp only [spectrumComplexBorelCalculus, complexContinuousCalculus, hre, him]

theorem complexContinuousCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (u : H) :
    ‖complexContinuousCalculus R hR f u‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂scalarMeasure R hR u := by
  rw [← spectrumComplexBorelCalculus_continuous, spectrumComplexBorelCalculus_norm_sq]
  rfl

end Erdos287.SpectralResolution
