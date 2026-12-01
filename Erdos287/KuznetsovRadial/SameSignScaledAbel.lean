import Erdos287.KuznetsovRadial.SameSignSearsEnergy

/-! Genuine dilated compact sources and their actual high-radius Abel inverse. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def positiveScaleEquiv (a : ℝ) (ha : 0 < a) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 a ha.ne')

lemma positiveScaleEquiv_apply (a : ℝ) (ha : 0 < a) (x : ℝ) : positiveScaleEquiv a ha x = a * x := rfl

def dilatedSchwartzDerivative (F : SchwartzMap ℝ ℂ) (a : ℝ) (ha : 0 < a) : SchwartzMap ℝ ℂ :=
  (a : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (positiveScaleEquiv a ha) F

lemma dilatedSchwartzDerivative_apply (F : SchwartzMap ℝ ℂ) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    dilatedSchwartzDerivative F a ha x = (a : ℂ) * F (a * x) := rfl

lemma sqrt_scaled_square_difference {a q s : ℝ} (ha : 0 < a) :
    Real.sqrt ((a * s) ^ 2 - (a * q) ^ 2) = a * Real.sqrt (s ^ 2 - q ^ 2) := by
  rw [show (a * s) ^ 2 - (a * q) ^ 2 = a ^ 2 * (s ^ 2 - q ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

lemma schwartzAbelKernel_dilated (F : SchwartzMap ℝ ℂ) {a q s : ℝ} (ha : 0 < a)
    (hq : 0 < q) (hs : q < s) :
    schwartzAbelKernel (dilatedSchwartzDerivative F a ha) q s =
      ((a ^ 2 : ℝ) : ℂ) * schwartzAbelKernel F (a * q) (a * s) := by
  rw [schwartzAbelKernel, dilatedSchwartzDerivative_apply, schwartzAbelKernel,
    sqrt_scaled_square_difference ha]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrC : ((Real.sqrt (s ^ 2 - q ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abelSquareRadius_pos hq hs).ne'
  field_simp
  <;> ring

theorem integral_schwartzAbelKernel_dilated (F : SchwartzMap ℝ ℂ) {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) :
    (∫ s : ℝ in Ioi q, schwartzAbelKernel (dilatedSchwartzDerivative F a ha) q s) =
      (a : ℂ) * ∫ s : ℝ in Ioi (a * q), schwartzAbelKernel F (a * q) s := by
  calc
    _ = ((a ^ 2 : ℝ) : ℂ) * ∫ s : ℝ in Ioi q, schwartzAbelKernel F (a * q) (a * s) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      exact schwartzAbelKernel_dilated F ha hq hs
    _ = _ := by
      rw [integral_comp_mul_left_Ioi _ q ha, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp

def dilatedPhysical {Y : ℝ} (g : LogTest Y) (a x : ℝ) : ℂ := g.physical (x / a)

def dilatedHankelSource {Y : ℝ} (g : LogTest Y) (a q : ℝ) : ℂ :=
  (a : ℂ) * hankelSourceTransform g (a * q)

def dilatedCosineSource {Y : ℝ} (g : LogTest Y) (a q : ℝ) : ℂ :=
  physicalCosineSource g (a * q)

theorem hasDerivAt_dilatedCosineSource {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (a q : ℝ) :
    HasDerivAt (dilatedCosineSource g a)
      (a • deriv (physicalCosineSource g) (a * q)) q := by
  have hd : HasDerivAt (fun r : ℝ => a * r) a q := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id q).const_mul a
  exact (((physicalCosineSource_contDiff g hY).differentiable (by simp) (a * q)).hasDerivAt).scomp q hd

/-- Actual dilation transports the proved Abel inverse to compact tests at arbitrary physical height. -/
theorem dilatedHankelSource_abel_inverse {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a q : ℝ} (ha : 1 ≤ a) (hq : 1 < q) :
    dilatedHankelSource g a q = -(2 / Real.pi : ℂ) * ∫ s : ℝ in Ioi q,
      schwartzAbelKernel (dilatedSchwartzDerivative (physicalCosineDerivativeSchwartz g hY) a
        (lt_of_lt_of_le zero_lt_one ha)) q s := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have haq : 1 < a * q := by nlinarith
  rw [integral_schwartzAbelKernel_dilated _ ha0 (zero_lt_one.trans hq), dilatedHankelSource,
    hankelSourceTransform_abelKernel g hY haq]
  ring

end

end Erdos287.KuznetsovRadial
