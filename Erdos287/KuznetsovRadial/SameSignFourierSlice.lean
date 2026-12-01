import Erdos287.KuznetsovRadial.SameSignFourierMarginal
import Erdos287.KuznetsovRadial.SameSignHankelSchwartz

/-! Actual Fourier slice identity for complex-plane Schwartz functions. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def sliceInverseKernel (F : SchwartzMap ℂ ℂ) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((((2 * Real.pi * p.1 * x : ℝ) : ℂ)) * Complex.I) *
    (𝓕 F : SchwartzMap ℂ ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

lemma integrable_sliceInverseKernel (F : SchwartzMap ℂ ℂ) (x : ℝ) :
    Integrable (sliceInverseKernel F x) (volume.prod volume) := by
  have hc : Continuous (sliceInverseKernel F x) := by unfold sliceInverseKernel; fun_prop
  apply (integrable_schwartzComplexPlane (𝓕 F)).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    simp only [sliceInverseKernel, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul, le_refl])

theorem schwartzComplexMarginal_fourier_inverse (F : SchwartzMap ℂ ℂ) (x : ℝ) :
    𝓕⁻ (schwartzComplexMarginal (𝓕 F)) x = F (x : ℂ) := by
  have hi0 : (𝓕⁻ (𝓕 F : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ) = F := FourierTransform.fourierInv_fourier_eq F
  have hi := congrArg (fun G : SchwartzMap ℂ ℂ => G (x : ℂ)) hi0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  have hinner (z : ℂ) : inner ℝ z (x : ℂ) = x * z.re := by simp [Complex.inner, Complex.mul_re]
  have hcomplex : (∫ z : ℂ, Complex.exp (((2 * Real.pi * z.re * x : ℝ) : ℂ) * Complex.I) *
      (𝓕 F : SchwartzMap ℂ ℂ) z) = F (x : ℂ) := by
    convert hi using 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      simp only [hinner, smul_eq_mul]
      congr 1
      congr 1
      push_cast
      ring)
  rw [Real.fourierInv_eq']
  trans ∫ s : ℝ, ∫ t : ℝ, sliceInverseKernel F x (s, t)
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro s
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, schwartzComplexMarginal]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      simp only [sliceInverseKernel, Prod.fst, Prod.snd]
      congr 1
      congr 1
      push_cast
      ring)
  · rw [← integral_prod _ (integrable_sliceInverseKernel F x)]
    trans ∫ z : ℂ, Complex.exp (((2 * Real.pi * z.re * x : ℝ) : ℂ) * Complex.I) *
      (𝓕 F : SchwartzMap ℂ ℂ) z
    · have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
        (fun z : ℂ => Complex.exp (((2 * Real.pi * z.re * x : ℝ) : ℂ) * Complex.I) *
          (𝓕 F : SchwartzMap ℂ ℂ) z)
      rw [Measure.volume_eq_prod] at hh
      convert hh using 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun p => by
        dsimp only [sliceInverseKernel]
        have he : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
        rw [he]
        simp)
    · exact hcomplex

/-- Fourier restriction to the real axis is the actual transverse Fourier marginal. -/
theorem schwartzComplexMarginal_fourier_slice (F : SchwartzMap ℂ ℂ) (s : ℝ) :
    schwartzComplexMarginal (𝓕 F) s = 𝓕 (realAxisSchwartz F : ℝ → ℂ) s := by
  let M : ℝ → ℂ := schwartzComplexMarginal (𝓕 F)
  have hM : Integrable M := integrable_schwartzComplexMarginal (𝓕 F)
  have he : 𝓕⁻ M = (realAxisSchwartz F : ℝ → ℂ) := by
    funext x
    exact schwartzComplexMarginal_fourier_inverse F x
  have hInv : Integrable (𝓕⁻ M) := by rw [he]; exact (realAxisSchwartz F).integrable
  have hFourier : Integrable (𝓕 M) := by
    apply hInv.comp_neg.congr
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [Real.fourierInv_eq_fourier_neg, neg_neg])
  have hh := hM.fourier_fourierInv_eq hFourier
    (continuous_schwartzComplexMarginal (𝓕 F)).continuousAt (v := s)
  rw [he] at hh
  exact hh.symm

end

end Erdos287.KuznetsovRadial
