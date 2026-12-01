import Erdos287.KuznetsovRadial.SameSignRadialSource
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual radial Schwartz source has its genuine J₀ Hankel Fourier transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe FourierTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def hankelSourceTransform {Y : ℝ} (g : LogTest Y) (s : ℝ) : ℂ :=
  ∫ r : ℝ in Ioi 0, nativeJNat 0 (s * r) * g.physical r

def radialFourierPolarIntegrand {Y : ℝ} (g : LogTest Y) (ξ : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ξ * p.1 * Real.cos p.2 : ℝ) : ℂ) * Complex.I) * g.physical p.1

lemma norm_radialFourierPolarIntegrand {Y : ℝ} (g : LogTest Y) (ξ : ℝ) (p : ℝ × ℝ) :
    ‖radialFourierPolarIntegrand g ξ p‖ = ‖g.physical p.1‖ := by
  simp only [radialFourierPolarIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
    sub_zero, Real.exp_zero, one_mul]

lemma integrable_radialFourierPolarIntegrand {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℝ) :
    IntegrableOn (radialFourierPolarIntegrand g ξ)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hg : IntegrableOn g.physical (Ioi 0) :=
    ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).integrableOn
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hc : Continuous (radialFourierPolarIntegrand g ξ) := by
    unfold radialFourierPolarIntegrand
    have hcont := (logTest_physical_contDiff g hY).continuous
    fun_prop
  apply (hg.norm.mul_prod hi).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [norm_radialFourierPolarIntegrand, mul_one, le_refl]

lemma radialFourierPolarIntegrand_inner_integral {Y : ℝ} (g : LogTest Y) (ξ r : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, radialFourierPolarIntegrand g ξ (r, θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * nativeJNat 0 ((2 * Real.pi * ξ * r : ℝ) : ℂ) * g.physical r := by
  unfold radialFourierPolarIntegrand
  simp only [Prod.fst, Prod.snd]
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he : (fun θ : ℝ => Complex.exp (((-2 * Real.pi * ξ * r * Real.cos θ : ℝ) : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp ((((-2 * Real.pi * ξ * r : ℝ) : ℂ) * (Real.cos θ : ℂ)) * Complex.I) := by
    funext θ
    push_cast
    rfl
  rw [he, integral_exp_cos_eq_nativeJNat_zero]
  have hn : (((-2 * Real.pi * ξ * r : ℝ) : ℂ)) = -(((2 * Real.pi * ξ * r : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hn, nativeJNat_neg]
  simp only [pow_zero, one_mul]
  push_cast
  rfl

/-- The actual source Fourier transform on the real radial axis, with exact 2π normalization. -/
theorem radialHankelSchwartz_fourier_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℝ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    radialFourierPolarIntegrand g ξ p
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hrC : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only
    rw [radialHankelSchwartz_apply, Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hinner : inner ℝ (Complex.polarCoord.symm p) (ξ : ℂ) = ξ * p.1 * Real.cos p.2 := by
      simp only [Complex.inner, Complex.polarCoord_symm_apply, map_mul, map_add,
        Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, Complex.neg_re, Complex.I_re]
      ring
    rw [hinner]
    simp only [Algebra.smul_def, radialFourierPolarIntegrand, Algebra.algebraMap_self_apply]
    change (p.1 : ℂ) * (Complex.exp _ * (g.physical p.1 / (p.1 : ℂ))) = _
    field_simp
    <;> ring
  · have hi := integrable_radialFourierPolarIntegrand g hY ξ
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [setIntegral_prod _ hi]
    simp_rw [radialFourierPolarIntegrand_inner_integral]
    rw [hankelSourceTransform, ← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- The Fourier transform of the actual source is radial on the full complex plane. -/
theorem radialHankelSchwartz_fourier_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℂ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) (‖ξ‖ : ℝ) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, norm_zero, Complex.ofReal_zero]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let c : Circle := ⟨ξ / (‖ξ‖ : ℂ), by
    simp [Submonoid.unitSphere, norm_div, Complex.norm_of_nonneg (norm_nonneg ξ), hnorm]⟩
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have hA : A (‖ξ‖ : ℂ) = ξ := by
    change (ξ / (‖ξ‖ : ℂ)) * (‖ξ‖ : ℂ) = ξ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)
  have he : (radialHankelSchwartz g hY : ℂ → ℂ) ∘ A = (radialHankelSchwartz g hY : ℂ → ℂ) := by
    funext z
    simp only [Function.comp_apply, radialHankelSchwartz_apply, A.norm_map]
  have hh := Real.fourier_comp_linearIsometry A (radialHankelSchwartz g hY : ℂ → ℂ) (‖ξ‖ : ℂ)
  rw [he, hA] at hh
  exact hh.symm

theorem radialHankelSchwartz_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (ξ : ℂ) :
    (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) ξ =
      ((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * ‖ξ‖) := by
  rw [radialHankelSchwartz_fourier_norm, radialHankelSchwartz_fourier_real]

end

end Erdos287.KuznetsovRadial
