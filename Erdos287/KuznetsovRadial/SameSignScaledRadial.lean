import Erdos287.KuznetsovRadial.SameSignNativeHankelPairing
import Erdos287.KuznetsovRadial.SameSignScaledAbel

/-! The actual radial Schwartz source and native J₀ transform of a physically dilated compact test. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem radialSchwartz_fourier_norm (F : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (ξ : ℂ) :
    (𝓕 F : SchwartzMap ℂ ℂ) ξ = (𝓕 F : SchwartzMap ℂ ℂ) (‖ξ‖ : ℝ) := by
  by_cases hξ : ξ = 0
  · simp only [hξ, norm_zero, Complex.ofReal_zero]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  let c : Circle := ⟨ξ / (‖ξ‖ : ℂ), by
    simp [Submonoid.unitSphere, norm_div, Complex.norm_of_nonneg (norm_nonneg ξ), hnorm]⟩
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have hA : A (‖ξ‖ : ℂ) = ξ := by
    change (ξ / (‖ξ‖ : ℂ)) * (‖ξ‖ : ℂ) = ξ
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm)
  have he : (F : ℂ → ℂ) ∘ A = (F : ℂ → ℂ) := by
    funext z
    dsimp only [Function.comp_apply]
    rw [hF (A z), A.norm_map, ← hF z]
  have hh := Real.fourier_comp_linearIsometry A (F : ℂ → ℂ) (‖ξ‖ : ℂ)
  rw [he, hA] at hh
  exact hh.symm

def complexPositiveScaleEquiv (a : ℝ) (ha : 0 < a) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 a ha.ne')

def dilatedRadialSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  (a : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv a⁻¹ (inv_pos.mpr ha)) (radialHankelSchwartz g hY)

lemma dilatedRadialSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilatedRadialSchwartz g hY a ha z = dilatedPhysical g a ‖z‖ / (‖z‖ : ℂ) := by
  change (a : ℂ)⁻¹ * radialHankelSchwartz g hY (a⁻¹ • z) = _
  rw [radialHankelSchwartz_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  by_cases hz : ‖z‖ = 0
  · simp only [hz, mul_zero, Complex.ofReal_zero, div_zero, mul_zero]
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    simp only [dilatedPhysical, ← div_eq_inv_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp

lemma dilatedRadialSchwartz_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) :
    dilatedRadialSchwartz g hY a ha r = dilatedPhysical g a r / (r : ℂ) := by
  rw [dilatedRadialSchwartz_apply, Complex.norm_of_nonneg hr]

lemma dilatedRadialSchwartz_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dilatedRadialSchwartz g hY a ha z = dilatedRadialSchwartz g hY a ha (‖z‖ : ℝ) := by
  rw [dilatedRadialSchwartz_real g hY a ha (norm_nonneg z), dilatedRadialSchwartz_apply]

theorem dilatedHankelSource_eq_integral {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) (q : ℝ) :
    dilatedHankelSource g a q =
      ∫ r : ℝ in Ioi 0, nativeJNat 0 ((q * r : ℝ) : ℂ) * dilatedPhysical g a r := by
  have hh := integral_comp_mul_left_Ioi' (fun r : ℝ =>
    nativeJNat 0 ((q * r : ℝ) : ℂ) * dilatedPhysical g a r) 0 ha
  rw [mul_zero] at hh
  rw [← hh, dilatedHankelSource, hankelSourceTransform, Complex.real_smul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only [dilatedPhysical]
  rw [mul_div_cancel_left₀ r ha.ne']
  congr 2
  push_cast
  ring

theorem dilatedRadialSchwartz_fourier_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (𝓕 (dilatedRadialSchwartz g hY a ha) : SchwartzMap ℂ ℂ) ξ =
      (2 * Real.pi : ℂ) * dilatedHankelSource g a (2 * Real.pi * ξ) := by
  rw [radialSchwartz_fourier_real _ (dilatedRadialSchwartz_norm g hY a ha),
    dilatedHankelSource_eq_integral g ha]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [dilatedRadialSchwartz_real g hY a ha hr.le]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

end

end Erdos287.KuznetsovRadial
