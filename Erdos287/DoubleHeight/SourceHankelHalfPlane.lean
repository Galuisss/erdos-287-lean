import Erdos287.DoubleHeight.SourceHalfPlanePolar
import Erdos287.KuznetsovRadial.SameSignShiftSchwartz
import Erdos287.KuznetsovRadial.SameSignMehlerBounds

/-! The actual shifted Hankel source under upper-half-plane polar integration. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial BesselTransform
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def unitHankelShiftSchwartz {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : SchwartzMap ℂ ℂ :=
  (2 * Real.pi : ℂ)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (complexPositiveScaleEquiv (1 / (2 * Real.pi)) (by positivity)) (shiftedHankelFrequency g hY)

lemma unitHankelShiftSchwartz_apply {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    unitHankelShiftSchwartz g hY z = hankelSourceTransform g (Real.sqrt (1 + ‖z‖ ^ 2)) := by
  change (2 * Real.pi : ℂ)⁻¹ *
    shiftedHankelFrequency g hY ((1 / (2 * Real.pi) : ℝ) • z) = _
  rw [shiftedHankelFrequency_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hs : 2 * Real.pi * ((1 / (2 * Real.pi)) * ‖z‖) = ‖z‖ := by
    field_simp
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

lemma unitHankelShiftSchwartz_real {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (r : ℝ) :
    unitHankelShiftSchwartz g hY r = hankelSourceTransform g (Real.sqrt (1 + r ^ 2)) := by
  rw [unitHankelShiftSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma unitHankelShiftSchwartz_norm {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) (z : ℂ) :
    unitHankelShiftSchwartz g hY z = unitHankelShiftSchwartz g hY (‖z‖ : ℝ) := by
  rw [unitHankelShiftSchwartz_apply, unitHankelShiftSchwartz_real]

/-- Concrete upper-half-plane polar Fubini for the full shifted native Hankel transform. -/
theorem sourceHankel_halfPlanePolar {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (F : ℝ → ℂ) (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ q in Ioi (0 : ℝ), ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
      ∫ θ in (0 : ℝ)..Real.pi, F (q * Real.cos θ)) =
      ∫ x : ℝ, F x * ∫ y in Ioi (0 : ℝ),
        hankelSourceTransform g (Real.sqrt (1 + x ^ 2 + y ^ 2)) := by
  have hp := radialSchwartz_halfPlanePolar (unitHankelShiftSchwartz g hY)
    (unitHankelShiftSchwartz_norm g hY) F hF hbound
  have hn (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simp only [unitHankelShiftSchwartz_real, unitHankelShiftSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, hn, ← add_assoc] at hp
  rw [hp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by dsimp only; rw [integral_mul_const]; ring)

lemma integral_sinh_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x : ℝ, f x) = ∫ u : ℝ, Real.cosh u • f (Real.sinh u) := by
  have hh := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u (_ : u ∈ (univ : Set ℝ)) => (Real.hasDerivAt_sinh u).hasDerivWithinAt)
    (Real.sinh_strictMono.monotone.monotoneOn univ) f
  simpa only [image_univ, Real.sinh_surjective.range_eq, Measure.restrict_univ] using hh

def sourceMehlerWeight (ν : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (ν * (Real.arsinh x : ℂ)) / (Real.cosh (Real.arsinh x) : ℂ)

lemma continuous_sourceMehlerWeight (ν : ℂ) : Continuous (sourceMehlerWeight ν) := by
  exact (Complex.continuous_exp.comp
    ((continuous_const : Continuous (fun _ : ℝ => ν)).mul
      (Complex.continuous_ofReal.comp Real.continuous_arsinh))).div
    (Complex.continuous_ofReal.comp (Real.continuous_cosh.comp Real.continuous_arsinh)) (fun x => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

lemma norm_sourceMehlerWeight_le_two {ν : ℂ} (hν : |ν.re| < 1) (x : ℝ) :
    ‖sourceMehlerWeight ν x‖ ≤ 2 := norm_exp_div_cosh_le_two hν _

/-- The actual weighted shifted-Hankel angular pairing equals the source's hyperbolic integral. -/
theorem sourceHankel_mehlerPolar {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : |ν.re| < 1) :
    (∫ q in Ioi (0 : ℝ), ((q : ℂ) * hankelSourceTransform g (Real.sqrt (1 + q ^ 2))) *
      ∫ θ in (0 : ℝ)..Real.pi, sourceMehlerWeight ν (q * Real.cos θ)) =
      ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * physicalCosineSource g (Real.cosh u) := by
  rw [sourceHankel_halfPlanePolar g hY (sourceMehlerWeight ν)
    (continuous_sourceMehlerWeight ν) (norm_sourceMehlerWeight_le_two hν)]
  have hrow (x : ℝ) : (∫ y in Ioi (0 : ℝ),
      hankelSourceTransform g (Real.sqrt (1 + x ^ 2 + y ^ 2))) =
        physicalCosineSource g (Real.cosh (Real.arsinh x)) := by
    rw [Real.cosh_arsinh, physicalCosineSource_eq_positive_hankelAbelRow g hY]
    simp only [hankelAbelRow, Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)]
  simp_rw [hrow]
  rw [integral_sinh_chart]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [sourceMehlerWeight]
  rw [Real.arsinh_sinh, Complex.real_smul]
  have hc : (Real.cosh u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  field_simp

end
end Erdos287.DoubleHeight
