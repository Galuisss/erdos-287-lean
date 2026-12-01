import Erdos287.KuznetsovRadial.SameSignHankelSchwartz

/-! Full genuine Hankel inversion for the actual compact logarithmic DI source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform SpectralProbe FourierTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

lemma integrable_hankelSourceTransform_kernel {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (s : ℝ) :
    IntegrableOn (fun r : ℝ => nativeJNat 0 (s * r) * g.physical r) (Ioi 0) := by
  have hg : IntegrableOn g.physical (Ioi 0) :=
    ((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).integrableOn
  have hc : Continuous (fun r : ℝ => nativeJNat 0 (s * r) * g.physical r) := by
    have hcont := (logTest_physical_contDiff g hY).continuous
    fun_prop
  apply hg.norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun r => by
    rw [norm_mul]
    have hJ := norm_nativeJNat_zero_real_le_one (s * r)
    simp only [Complex.ofReal_mul] at hJ
    exact mul_le_of_le_one_left (norm_nonneg (g.physical r)) hJ)

theorem continuous_hankelSourceTransform {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Continuous (hankelSourceTransform g) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  unfold hankelSourceTransform
  apply continuousAt_of_dominated (bound := fun r : ℝ => ‖g.physical r‖)
  · exact Eventually.of_forall (fun t => (integrable_hankelSourceTransform_kernel g hY t).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro t
    exact Eventually.of_forall (fun r => by
      rw [norm_mul]
      have hJ := norm_nativeJNat_zero_real_le_one (t * r)
      simp only [Complex.ofReal_mul] at hJ
      exact mul_le_of_le_one_left (norm_nonneg (g.physical r)) hJ)
  · exact (((logTest_physical_contDiff g hY).continuous.integrable_of_hasCompactSupport
      (logTest_physical_hasCompactSupport g hY)).norm).integrableOn
  · exact Eventually.of_forall (fun r => by
      have hc : Continuous (fun t : ℝ => nativeJNat 0 (t * r) * g.physical r) := by fun_prop
      exact hc.continuousAt)

theorem integrable_hankelSourceTransform_weight {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    IntegrableOn (fun s : ℝ => (s : ℂ) * hankelSourceTransform g s) (Ioi 0) := by
  have hi := (integrable_realAxisSchwartz_mul (𝓕 (radialHankelSchwartz g hY))).integrableOn (s := Ioi (0 : ℝ))
  have he : (fun r : ℝ => (r : ℂ) * (𝓕 (radialHankelSchwartz g hY) : SchwartzMap ℂ ℂ) r) =
      fun r : ℝ => (((2 * Real.pi * r : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * r)) := by
    funext r
    rw [radialHankelSchwartz_fourier_real]
    push_cast
    ring
  rw [he] at hi
  have hh := (integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ => (s : ℂ) * hankelSourceTransform g s) 0
      (by positivity : 0 < 2 * Real.pi)).mp hi
  simpa only [mul_zero] using hh

lemma radialSchwartz_inverse_real (F : SchwartzMap ℂ ℂ)
    (hF : ∀ z : ℂ, F z = F (‖z‖ : ℝ)) (x : ℝ) :
    (𝓕⁻ F : SchwartzMap ℂ ℂ) x =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nativeJNat 0 ((2 * Real.pi * x * r : ℝ) : ℂ) * ((r : ℂ) * F r) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have hh := radialSchwartz_fourier_real F hF (-x)
  rw [SchwartzMap.fourier_coe] at hh
  simp only [Complex.ofReal_neg] at hh
  rw [hh]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [show (((2 * Real.pi * (-x) * r : ℝ) : ℂ)) = -(((2 * Real.pi * x * r : ℝ) : ℂ)) by
    push_cast; ring, nativeJNat_neg]
  simp only [pow_zero, one_mul]

/-- Complete actual Hankel inversion, from the native two-dimensional Schwartz Fourier inverse. -/
theorem hankelSourceTransform_inverse {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    g.physical x / (x : ℂ) = ∫ s : ℝ in Ioi 0,
      nativeJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s) := by
  have hi := radialSchwartz_inverse_real (𝓕 (radialHankelSchwartz g hY))
    (radialHankelSchwartz_fourier_norm g hY) x
  rw [fourierInv_fourier_eq, radialHankelSchwartz_real g hY hx.le] at hi
  simp_rw [radialHankelSchwartz_fourier_real] at hi
  let G : ℝ → ℂ := fun s => nativeJNat 0 ((x * s : ℝ) : ℂ) * ((s : ℂ) * hankelSourceTransform g s)
  calc
    _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0,
        nativeJNat 0 ((2 * Real.pi * x * r : ℝ) : ℂ) *
          ((r : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * hankelSourceTransform g (2 * Real.pi * r))) := hi
    _ = ((2 * Real.pi : ℝ) : ℂ) * ∫ r : ℝ in Ioi 0, G (2 * Real.pi * r) := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by
        dsimp only [G]
        rw [show x * (2 * Real.pi * r) = 2 * Real.pi * x * r by ring]
        push_cast
        ring)
    _ = _ := by
      have hh := integral_comp_mul_left_Ioi' G 0 (by positivity : 0 < 2 * Real.pi)
      rw [mul_zero, Algebra.smul_def] at hh
      convert! hh using 1

end

end Erdos287.KuznetsovRadial
