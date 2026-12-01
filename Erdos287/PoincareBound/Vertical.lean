module

public import Erdos287.PoincareBound.Synthesis
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Scale-invariant vertical mass for the true square-root-height Fourier profiles. -/

@[expose] public section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set
open scoped Classical

def logMass (g : ℝ → ℂ) : ℝ := ∫ y in Ioi (0 : ℝ), ‖g y‖ ^ 2 / y

def sqrtProfile (g : ℝ → ℂ) (a y : ℝ) : ℂ := (Real.sqrt y : ℂ) * g (a * y)

theorem sqrtProfile_continuous {g : ℝ → ℂ} (hg : Continuous g) (a : ℝ) :
    Continuous (sqrtProfile g a) :=
  (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul
    (hg.comp (continuous_const.mul continuous_id))

theorem logMass_dilate (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    logMass (fun y => g (a * y)) = logMass g := by
  have hpoint {y : ℝ} (hy : 0 < y) :
      ‖g (a * y)‖ ^ 2 / y = a * (‖g (a * y)‖ ^ 2 / (a * y)) := by
    field_simp
  unfold logMass
  calc
    _ = ∫ y in Ioi (0 : ℝ), a * (‖g (a * y)‖ ^ 2 / (a * y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => hpoint hy)
    _ = a * ∫ y in Ioi (0 : ℝ), ‖g (a * y)‖ ^ 2 / (a * y) := integral_const_mul _ _
    _ = a * (a⁻¹ * ∫ y in Ioi (0 : ℝ), ‖g y‖ ^ 2 / y) := by
      rw [integral_comp_mul_left_Ioi (fun y => ‖g y‖ ^ 2 / y) 0 ha]
      simp only [mul_zero, smul_eq_mul]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem sqrtProfile_mass (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * ‖sqrtProfile g a y‖ ^ 2) = logMass g := by
  calc
    _ = logMass (fun y => g (a * y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [sqrtProfile, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hy.le]
      field_simp
    _ = _ := logMass_dilate g ha

theorem sqrtProfile_heightSupport {g : ℝ → ℂ} {l u a : ℝ} (ha : 0 < a)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) {y : ℝ} (hy : sqrtProfile g a y ≠ 0) :
    l / a ≤ y ∧ y ≤ u / a := by
  have hg : g (a * y) ≠ 0 := by intro h; exact hy (by simp [sqrtProfile, h])
  have hc := hcut (a * y) hg
  exact ⟨(div_le_iff₀ ha).mpr (by linarith), (le_div_iff₀ ha).mpr (by linarith)⟩

theorem sqrtProfile_uniform_heightSupport {g : ℝ → ℂ} {l u a P : ℝ}
    (hl : 0 < l) (hP : 0 < P) (ha : 1 ≤ a) (haP : a ≤ 2 * P)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) {y : ℝ} (hy : sqrtProfile g a y ≠ 0) :
    l / (2 * P) ≤ y ∧ y ≤ u := by
  have ha0 : 0 < a := by linarith
  have hg : g (a * y) ≠ 0 := by intro h; exact hy (by simp [sqrtProfile, h])
  have hc := hcut (a * y) hg
  have hy0 : 0 < y := by
    by_contra h
    have hmul := mul_nonpos_of_nonneg_of_nonpos ha0.le (le_of_not_gt h)
    linarith
  have hmul := mul_le_mul_of_nonneg_right haP hy0.le
  have hmul' := mul_le_mul_of_nonneg_right ha hy0.le
  exact ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * P)).mpr (by linarith), by nlinarith⟩

theorem integrableOn_vertical_mass {g : ℝ → ℂ} (hg : Continuous g) {l u : ℝ}
    (hl : 0 < l) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) :
    IntegrableOn (fun y => (1 / y ^ 2) * ‖g y‖ ^ 2) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun y => (1 / y ^ 2) * ‖g y‖ ^ 2) (Icc l u) :=
    (continuousOn_const.div (continuous_pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt (hl.trans_le hy.1)))).mul (hg.norm.pow 2).continuousOn
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro y hy
  have hzero : g y = 0 := by
    by_contra h
    exact hy.2 (hcut y h)
  simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]

theorem integrableOn_sqrtProfile_mass {g : ℝ → ℂ} (hg : Continuous g) {l u a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) :
    IntegrableOn (fun y => (1 / y ^ 2) * ‖sqrtProfile g a y‖ ^ 2) (Ioi (0 : ℝ)) :=
  integrableOn_vertical_mass (sqrtProfile_continuous hg a) (div_pos hl ha)
    (fun y hy => sqrtProfile_heightSupport ha hcut hy)

end

end Erdos287.PoincareBound
