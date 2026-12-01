import Erdos287.KuznetsovRadial.SameSignFourierSlice

/-! The actual radial-source real-axis Fourier restriction is its physical cosine source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

lemma physicalSourceLaplace_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    physicalSourceLaplace g (-(((2 * Real.pi * s : ℝ) : ℂ)) * Complex.I) =
      (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold physicalSourceLaplace compactLaplaceMoment
  simp only [iteratedDeriv_zero, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    change Complex.exp _ * physicalSourceDensity g x = Complex.exp _ * physicalSourceDensity g x
    congr 1
    congr 1
    push_cast
    ring)

def negativePhysicalSourceSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv (physicalSourceSchwartz g hY)

lemma negativePhysicalSourceSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    negativePhysicalSourceSchwartz g hY x = physicalSourceDensity g (-x) := rfl

lemma realAxis_radialSource_even_decomposition {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    realAxisSchwartz (radialHankelSchwartz g hY) =
      physicalSourceSchwartz g hY + negativePhysicalSourceSchwartz g hY := by
  apply SchwartzMap.ext
  intro x
  change radialHankelSchwartz g hY (x : ℂ) = physicalSourceDensity g x + physicalSourceDensity g (-x)
  rw [radialHankelSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hn : ¬0 < -x := not_lt_of_ge (neg_nonpos.mpr hx)
    simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hn, zero_div, add_zero]
  · rw [abs_of_neg hx]
    have hn : ¬0 < x := not_lt_of_ge hx.le
    simp only [physicalSourceDensity, LogTest.physical, ite_eq_right hn, zero_div, zero_add]

lemma negativePhysicalSourceSchwartz_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    (𝓕 (negativePhysicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s =
      (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) (-s) := by
  have hh := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := ℝ))
    (physicalSourceSchwartz g hY : ℝ → ℂ) s
  exact hh

lemma physicalDampedCosine_zero_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    physicalDampedCosine g 0 (2 * Real.pi * s) =
      ((𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) s +
        (𝓕 (physicalSourceSchwartz g hY) : SchwartzMap ℝ ℂ) (-s)) / 2 := by
  rw [physicalDampedCosine]
  simp only [Complex.ofReal_zero, zero_add, zero_sub]
  rw [show -Complex.I * (((2 * Real.pi * s : ℝ) : ℂ)) =
    -(((2 * Real.pi * s : ℝ) : ℂ)) * Complex.I by ring, physicalSourceLaplace_fourier g hY]
  rw [show -(-Complex.I) * (((2 * Real.pi * s : ℝ) : ℂ)) =
    -(((2 * Real.pi * (-s) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    physicalSourceLaplace_fourier g hY]

/-- Actual Fourier restriction of the concrete radial Schwartz source. -/
theorem realAxis_radialSource_fourier {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    (𝓕 (realAxisSchwartz (radialHankelSchwartz g hY)) : SchwartzMap ℝ ℂ) s =
      2 * physicalCosineSource g (2 * Real.pi * s) := by
  rw [realAxis_radialSource_even_decomposition, FourierTransform.fourier_add]
  simp only [SchwartzMap.add_apply]
  rw [negativePhysicalSourceSchwartz_fourier]
  have hh := physicalDampedCosine_zero_fourier g hY s
  rw [physicalDampedCosine_zero] at hh
  linear_combination -2 * hh

end

end Erdos287.KuznetsovRadial
