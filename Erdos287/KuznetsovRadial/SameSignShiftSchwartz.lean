import Erdos287.KuznetsovRadial.SameSignScaledRadial

/-! The actual radial Schwartz spectrum obtained by shifting the native Hankel radius. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def unitBesselRadius (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

lemma unitBesselRadius_temperate : Function.HasTemperateGrowth unitBesselRadius := by
  change Function.HasTemperateGrowth (fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2))
  simp_rw [Real.sqrt_eq_rpow]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow ℂ (1 / 2)

lemma unitBesselRadius_proper :
    ∃ (k : ℕ) (C : ℝ), ∀ z : ℂ, ‖z‖ ≤ C * (1 + ‖unitBesselRadius z‖) ^ k := by
  refine ⟨1, 1, fun z => ?_⟩
  rw [pow_one, one_mul, Real.norm_eq_abs, unitBesselRadius,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.le_sqrt_of_sq_le (by linarith : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 2)).trans
    (le_add_of_nonneg_left zero_le_one)

def radialBesselLift (F : SchwartzMap ℝ ℂ) : SchwartzMap ℂ ℂ :=
  SchwartzMap.compCLM ℂ unitBesselRadius_temperate unitBesselRadius_proper F

lemma radialBesselLift_apply (F : SchwartzMap ℝ ℂ) (z : ℂ) :
    radialBesselLift F z = F (Real.sqrt (1 + ‖z‖ ^ 2)) := rfl

lemma radialBesselLift_norm (F : SchwartzMap ℝ ℂ) (z : ℂ) :
    radialBesselLift F z = radialBesselLift F (‖z‖ : ℝ) := by
  simp only [radialBesselLift_apply, Complex.norm_of_nonneg (norm_nonneg z)]

def shiftedHankelFrequency {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv (2 * Real.pi) (by positivity))
    (radialBesselLift (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (positiveScaleEquiv (1 / (2 * Real.pi)) (by positivity))
      (realAxisSchwartz (𝓕 (radialHankelSchwartz g hY)))))

lemma shiftedHankelFrequency_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    shiftedHankelFrequency g hY z = (2 * Real.pi : ℂ) *
      hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * ‖z‖) ^ 2)) := by
  change (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ)
    (((1 / (2 * Real.pi)) * Real.sqrt (1 + ‖(2 * Real.pi : ℝ) • z‖ ^ 2) : ℝ) : ℂ) = _
  rw [radialHankelSchwartz_fourier_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2
  field_simp [Real.pi_ne_zero]

lemma shiftedHankelFrequency_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (r : ℝ) :
    shiftedHankelFrequency g hY r = (2 * Real.pi : ℂ) *
      hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * r) ^ 2)) := by
  rw [shiftedHankelFrequency_apply, Complex.norm_real, Real.norm_eq_abs]
  congr 3
  rw [mul_pow, mul_pow, sq_abs]
  ring

lemma shiftedHankelFrequency_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    shiftedHankelFrequency g hY z = shiftedHankelFrequency g hY (‖z‖ : ℝ) := by
  simp only [shiftedHankelFrequency_apply, Complex.norm_of_nonneg (norm_nonneg z)]

end

end Erdos287.KuznetsovRadial
