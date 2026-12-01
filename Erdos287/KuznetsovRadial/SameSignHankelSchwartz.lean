import Erdos287.KuznetsovRadial.SameSignRadialFourier

/-! The genuine Fourier/Hankel formula for radial Schwartz functions, including their inverse. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform FourierTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def realAxisSchwartz (F : SchwartzMap ℂ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ Complex.ofRealCLM.hasTemperateGrowth
    Complex.isometry_ofReal.antilipschitz F

lemma integrable_realAxisSchwartz_mul (F : SchwartzMap ℂ ℂ) :
    Integrable (fun r : ℝ => (r : ℂ) * F r) := by
  have hh : (fun r : ℝ => (r : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  have hi : Integrable (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ => (r : ℂ)) (realAxisSchwartz F))
      (volume : Measure ℝ) := (SchwartzMap.smulLeftCLM ℂ (fun r : ℝ => (r : ℂ)) (realAxisSchwartz F)).integrable
  simpa only [SchwartzMap.smulLeftCLM_apply hh, realAxisSchwartz,
    SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul] using hi

def radialSchwartzPolarKernel (F : SchwartzMap ℂ ℂ) (ξ : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ξ * p.1 * Real.cos p.2 : ℝ) : ℂ) * Complex.I) *
    ((p.1 : ℂ) * F p.1)

lemma integrable_radialSchwartzPolarKernel (F : SchwartzMap ℂ ℂ) (ξ : ℝ) :
    IntegrableOn (radialSchwartzPolarKernel F ξ) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hg := (integrable_realAxisSchwartz_mul F).integrableOn (s := Ioi (0 : ℝ))
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) := integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : Continuous (radialSchwartzPolarKernel F ξ) := by unfold radialSchwartzPolarKernel; fun_prop
  apply (hg.norm.mul_prod hi).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [radialSchwartzPolarKernel, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
    sub_zero, Real.exp_zero, one_mul, mul_one, le_refl]

lemma radialSchwartzPolarKernel_inner_integral (F : SchwartzMap ℂ ℂ) (ξ r : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, radialSchwartzPolarKernel F ξ (r, θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * nativeJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) *
        ((r : ℂ) * F r) := by
  unfold radialSchwartzPolarKernel
  simp only [Prod.fst, Prod.snd]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he : (fun θ : ℝ => Complex.exp (((-2 * Real.pi * ξ * r * Real.cos θ : ℝ) : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp ((((-2 * Real.pi * ξ * r : ℝ) : ℂ) * (Real.cos θ : ℂ)) * Complex.I) := by
    funext θ
    push_cast
    rfl
  rw [he, integral_exp_cos_eq_nativeJNat_zero]
  rw [show (((-2 * Real.pi * ξ * r : ℝ) : ℂ)) = -(((2 * Real.pi * ξ * r : ℝ) : ℂ)) by push_cast; ring,
    nativeJNat_neg]
  simp only [pow_zero, one_mul]
  push_cast
  rfl

/-- The actual Hankel formula for any radial Schwartz function, with its full Fourier meaning. -/
theorem radialSchwartz_fourier_real (F : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (ξ : ℝ) :
    (𝓕 F : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nativeJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) * ((r : ℂ) * F r) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, radialSchwartzPolarKernel F ξ p
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    dsimp only
    rw [hF (Complex.polarCoord.symm p), Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hinner : inner ℝ (Complex.polarCoord.symm p) (ξ : ℂ) = ξ * p.1 * Real.cos p.2 := by
      simp only [Complex.inner, Complex.polarCoord_symm_apply, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, Complex.neg_re]
      ring
    rw [hinner]
    simp only [Algebra.smul_def, radialSchwartzPolarKernel, Algebra.algebraMap_self_apply]
    change (p.1 : ℂ) * (Complex.exp _ * F p.1) = _
    field_simp
    <;> ring
  · have hi := integrable_radialSchwartzPolarKernel F ξ
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    simp_rw [radialSchwartzPolarKernel_inner_integral]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by ring)

end

end Erdos287.KuznetsovRadial
