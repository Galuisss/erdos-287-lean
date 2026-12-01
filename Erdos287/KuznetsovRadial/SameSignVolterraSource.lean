import Erdos287.KuznetsovRadial.SameSignHankelShift
import Erdos287.KuznetsovRadial.SameSignHankelShiftCoordinates
import Erdos287.KuznetsovRadial.SameSignShiftSchwartz
import Erdos287.DoubleHeight.SameSignVolterraProfile

/-! A concrete Schwartz inverse source for the Neumann complement of every compact DI test. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform HolomorphicPoincare DoubleHeight
open scoped Topology FourierTransform ContDiff

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def shiftedHankelSource {Y : ℝ} (g : LogTest Y) (q : ℝ) : ℂ :=
  hankelSourceTransform g (hankelShiftRadius q)

lemma continuous_shiftedHankelSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Continuous (shiftedHankelSource g) :=
  (continuous_hankelSourceTransform g hY).comp (by unfold hankelShiftRadius; fun_prop)

lemma integrable_shiftedHankelSource_weight {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    IntegrableOn (fun q : ℝ => (q : ℂ) * shiftedHankelSource g q) (Ioi 0) := by
  have hi := (integrable_realAxisSchwartz_mul (shiftedHankelFrequency g hY)).integrableOn
    (s := Ioi (0 : ℝ))
  have he : (fun r : ℝ => (r : ℂ) * shiftedHankelFrequency g hY r) =
      fun r : ℝ => (((2 * Real.pi * r : ℝ) : ℂ) * shiftedHankelSource g (2 * Real.pi * r)) := by
    funext r
    rw [shiftedHankelFrequency_real]
    simp only [shiftedHankelSource, hankelShiftRadius]
    push_cast
    ring
  rw [he] at hi
  have hh := (integrableOn_Ioi_comp_mul_left_iff
    (fun q : ℝ => (q : ℂ) * shiftedHankelSource g q) 0
      (by positivity : 0 < 2 * Real.pi)).mp hi
  simpa only [mul_zero] using hh

def sameSignVolterraSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) : ℂ :=
  (x : ℂ) * (𝓕⁻ (shiftedHankelFrequency g hY) : SchwartzMap ℂ ℂ) x

lemma sameSignVolterraSource_contDiff {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    ContDiff ℝ ∞ (sameSignVolterraSource g hY) := by
  exact Complex.ofRealCLM.contDiff.mul
    (((𝓕⁻ (shiftedHankelFrequency g hY) : SchwartzMap ℂ ℂ).smooth ⊤).comp Complex.ofRealCLM.contDiff)

lemma sameSignVolterraSource_eq_radialInverseSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (x : ℝ) :
    sameSignVolterraSource g hY x = radialInverseSource (shiftedHankelSource g) x := by
  have hh := radialSchwartz_inverse_real (shiftedHankelFrequency g hY)
    (shiftedHankelFrequency_norm g hY) x
  unfold sameSignVolterraSource
  rw [hh]
  simp_rw [shiftedHankelFrequency_real]
  let K : ℝ → ℂ := fun q => nativeJNat 0 (((x * q : ℝ) : ℂ)) * ((q : ℂ) * shiftedHankelSource g q)
  have he : (∫ r : ℝ in Ioi 0, nativeJNat 0 (((2 * Real.pi * x * r : ℝ) : ℂ)) *
      ((r : ℂ) * ((2 * Real.pi : ℂ) * hankelSourceTransform g (Real.sqrt (1 + (2 * Real.pi * r) ^ 2))))) =
        ∫ r : ℝ in Ioi 0, K (2 * Real.pi * r) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only [K, shiftedHankelSource, hankelShiftRadius]
    rw [show x * (2 * Real.pi * r) = 2 * Real.pi * x * r by ring]
    push_cast
    ring
  rw [he]
  have hs := integral_comp_mul_left_Ioi' K 0 (by positivity : 0 < 2 * Real.pi)
  rw [mul_zero] at hs
  have hk : radialInverseSource (shiftedHankelSource g) x = (x : ℂ) * ∫ q : ℝ in Ioi 0, K q := by
    unfold radialInverseSource
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q _
    dsimp only [K]
    rw [mul_comm q x]
  rw [hk, ← hs]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]

lemma radialShiftedSource_shiftedHankelSource {Y : ℝ} (g : LogTest Y) (x : ℝ) :
    radialShiftedSource (shiftedHankelSource g) x = hankelContinuousComplement g x := by
  have hh := integral_hankelShiftRadius (fun t : ℝ =>
    nativeJNat 0 (((x * t : ℝ) : ℂ)) * hankelSourceTransform g t)
  unfold radialShiftedSource hankelContinuousComplement
  congr 1
  calc
    _ = ∫ q : ℝ in Ioi 0, q •
        (nativeJNat 0 (((x * hankelShiftRadius q : ℝ) : ℂ)) * hankelSourceTransform g (hankelShiftRadius q)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      simp only [shiftedHankelSource, hankelShiftRadius, Complex.real_smul]
      rw [add_comm (q ^ 2) 1, mul_comm x]
      ring
    _ = ∫ t : ℝ in Ioi 1, t •
        (nativeJNat 0 (((x * t : ℝ) : ℂ)) * hankelSourceTransform g t) := hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [Complex.real_smul]
      ring

/-- The exact native Schwartz source whose Sonine image is the full Neumann complement. -/
theorem sameSignVolterraTransform_source {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    sameSignVolterraTransform (sameSignVolterraSource g hY) x = g.physical x - neumannProjection g x := by
  have hh := radialShiftedSource_eq_sonine (continuous_shiftedHankelSource g hY)
    (integrable_shiftedHankelSource_weight g hY) hx.le
  simp_rw [← sameSignVolterraSource_eq_radialInverseSource g hY] at hh
  rw [radialShiftedSource_shiftedHankelSource,
    hankelContinuousComplement_eq_physical_sub_neumannProjection g hY hx] at hh
  simpa only [sameSignVolterraTransform, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat] using hh.symm

end

end Erdos287.KuznetsovRadial
