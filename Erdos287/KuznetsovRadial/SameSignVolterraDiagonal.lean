import Erdos287.KuznetsovRadial.SameSignPhysicalCutoff

/-! The actual inverse-source mass is the native Hankel value required by the ordinary trace diagonal. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform FourierTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma radialSchwartz_fourierInv_norm (G : SchwartzMap ℂ ℂ)
    (hG : ∀ z : ℂ, G z = G (‖z‖ : ℝ)) (z : ℂ) :
    (𝓕⁻ G : SchwartzMap ℂ ℂ) z = (𝓕⁻ G : SchwartzMap ℂ ℂ) (‖z‖ : ℝ) := by
  have h₁ := radialSchwartz_fourier_norm G hG (-z)
  have h₂ := radialSchwartz_fourier_norm G hG (-((‖z‖ : ℝ) : ℂ))
  simp only [norm_neg, Complex.norm_of_nonneg (norm_nonneg z)] at h₁ h₂
  simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe] using
    h₁.trans h₂.symm

/-- The true physical inverse-source total mass is its original J₀ Hankel transform at one. -/
theorem integral_sameSignVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    (∫ p : ℝ in Ioi 0, sameSignVolterraSource g hY p) = hankelSourceTransform g 1 := by
  have hF := radialSchwartz_fourierInv_norm (shiftedHankelFrequency g hY)
    (shiftedHankelFrequency_norm g hY)
  have hh := radialSchwartz_fourier_real (𝓕⁻ (shiftedHankelFrequency g hY)) hF (0 : ℝ)
  rw [fourier_fourierInv_eq, shiftedHankelFrequency_real] at hh
  have hJ : nativeJNat 0 (0 : ℂ) = 1 := by simp [nativeJNat, Complex.besselJ_zero]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one,
    Complex.ofReal_zero, zero_mul, hJ, one_mul] at hh
  apply mul_left_cancel₀ (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity) : (2 * Real.pi : ℂ) ≠ 0)
  simpa only [sameSignVolterraSource, Complex.ofReal_mul, Complex.ofReal_ofNat] using hh.symm

theorem integral_cutoffVolterraSource_tendsto {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => ∫ p : ℝ in Ioi 0, cutoffVolterraSource g hY R p) atTop
      (𝓝 (hankelSourceTransform g 1)) := by
  rw [← integral_sameSignVolterraSource g hY]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ => ‖sameSignVolterraSource g hY p‖)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (cutoffVolterraSource_contDiff g hY hR).continuous.aestronglyMeasurable
  · exact Eventually.of_forall (fun R => Eventually.of_forall (norm_cutoffVolterraSource_le g hY R))
  · exact (integrable_sameSignVolterraSource g hY).norm.integrableOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact cutoffVolterraSource_tendsto g hY hp

end

end Erdos287.KuznetsovRadial
