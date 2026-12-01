import Erdos287.KuznetsovRadial.SameSignPhysicalFourier

/-! The actual physical cosine source is a native Schwartz function on its full real argument. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ContDiff

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def cosinePhysicalScale : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
    (Units.mk0 ((2 * Real.pi)⁻¹) (inv_ne_zero (by positivity)))

lemma cosinePhysicalScale_apply (q : ℝ) : cosinePhysicalScale q = q / (2 * Real.pi) := by
  change (2 * Real.pi)⁻¹ * q = q / (2 * Real.pi)
  ring

def physicalCosineSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  (1 / 2 : ℂ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cosinePhysicalScale
    (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY))))

theorem physicalCosineSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (q : ℝ) :
    physicalCosineSchwartz g hY q = physicalCosineSource g q := by
  change (1 / 2 : ℂ) * (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY)) : SchwartzMap ℝ ℂ)
    (cosinePhysicalScale q) = _
  rw [cosinePhysicalScale_apply, realAxis_radialSource_fourier,
    show 2 * Real.pi * (q / (2 * Real.pi)) = q by field_simp]
  ring

theorem physicalCosineSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (physicalCosineSource g) := by
  have he : (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g :=
    funext (physicalCosineSchwartz_apply g hY)
  rw [← he]
  exact (physicalCosineSchwartz g hY).smooth ⊤

theorem integrable_physicalCosineSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Integrable (physicalCosineSource g) := by
  have he : (physicalCosineSchwartz g hY : ℝ → ℂ) = physicalCosineSource g :=
    funext (physicalCosineSchwartz_apply g hY)
  rw [← he]
  exact (physicalCosineSchwartz g hY).integrable

end

end Erdos287.KuznetsovRadial
