import Erdos287.KuznetsovRadial.SameSignFourierEnergy
import Erdos287.LogTanhFourier

/-! The genuine Sears–Titchmarsh continuous spectral energy, with exact t tanh πt weight. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology FourierTransform ComplexConjugate

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma sameSignKernel_neg (t : ℂ) (x : ℝ) : sameSignKernel (-t) x = sameSignKernel t x := by
  by_cases ht : t = 0
  · simp [ht]
  · simp only [sameSignKernel, neg_eq_zero, ht, ite_false, mul_neg, neg_mul,
      neg_neg, Complex.sinh_neg, div_neg]
    ring

lemma sameSignTransform_neg {Y : ℝ} (g : LogTest Y) (t : ℂ) :
    sameSignTransform g.physical (-t) = sameSignTransform g.physical t := by
  simp only [sameSignTransform_eq_logIntegral, sameSignKernel_neg]

lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hh : |Real.sinh u| ≤ Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u, Real.cosh_pos u, abs_nonneg (Real.sinh u), sq_abs (Real.sinh u)]
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _)]
  exact (div_le_one (Real.cosh_pos _)).mpr hh

def sameSignContinuousEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform g.physical (t : ℂ) *
    conj (sameSignTransform h.physical (t : ℂ))

lemma sameSignContinuousEnergyDensity_neg {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (t : ℝ) :
    sameSignContinuousEnergyDensity g h (-t) = sameSignContinuousEnergyDensity g h t := by
  simp only [sameSignContinuousEnergyDensity, Complex.ofReal_neg, sameSignTransform_neg,
    mul_neg, Real.tanh_neg, neg_mul_neg]
  push_cast
  ring

theorem integrable_sameSignContinuousEnergyDensity {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) : Integrable (sameSignContinuousEnergyDensity g h) := by
  let C : ℝ := Real.exp 200 * (1 + Real.log (2 * Z)) * derivativeBudget h
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (2 * Z) := Real.log_nonneg (by linarith)
    have hD := derivativeBudget_nonneg h
    dsimp [C]
    positivity
  have hT : Continuous (fun t : ℝ => Real.tanh (Real.pi * t)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  have hc : Continuous (fun t : ℝ => (Real.tanh (Real.pi * t) : ℂ) *
      conj (sameSignTransform h.physical (t : ℂ))) := by
    exact (Complex.continuous_ofReal.comp hT).mul
      (Complex.continuous_conj.comp (continuous_sameSignTransform_real h hZ))
  have hb : ∀ᵐ t : ℝ, ‖(Real.tanh (Real.pi * t) : ℂ) * conj (sameSignTransform h.physical (t : ℂ))‖ ≤ C := by
    exact Eventually.of_forall (fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
      apply (mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_le_one _)).trans
      exact (sameSignTransform_real_upper h hZ).trans (div_le_self hC (one_le_pow₀ (by linarith [abs_nonneg t]))))
  have hi := (integrable_mul_sameSignTransform_real g hY).mul_bdd hc.aestronglyMeasurable hb
  exact hi.congr (Eventually.of_forall (fun t => by
    dsimp only [sameSignContinuousEnergyDensity]
    push_cast
    ring))

lemma sameSignFourierEnergyDensity_eq_scaled {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z) (w : ℝ) :
    sameSignFourierEnergyDensity g h w =
      -(1 / (2 * Real.pi) : ℂ) * sameSignContinuousEnergyDensity g h (Real.pi * w) := by
  by_cases hw : w = 0
  · subst w
    simp only [sameSignFourierEnergyDensity, sameSignContinuousEnergyDensity, zero_pow (by decide : 2 ≠ 0),
      Complex.ofReal_zero, zero_mul, mul_zero, Real.tanh_zero]
  · rw [sameSignFourierEnergyDensity, fourier_logTanhKernel hw, sameSignContinuousEnergyDensity,
      show Real.pi * (Real.pi * w) = Real.pi ^ 2 * w by ring]
    push_cast
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> ring

/-- Exact full-line Sears–Titchmarsh energy for actual native test transforms. -/
theorem highHankelEnergy_eq_sears_full {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) :
    highHankelEnergy g h = (2 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ, sameSignContinuousEnergyDensity g h t := by
  rw [highHankelEnergy_eq_sameSignFourierEnergy g h hY hZ]
  simp_rw [sameSignFourierEnergyDensity_eq_scaled g h]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr Real.pi_pos), Complex.real_smul]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  <;> ring

/-- The actual continuous spectral energy has precisely the native t tanh(πt) density. -/
theorem highHankelEnergy_eq_sears_positive {Y Z : ℝ} (g : LogTest Y) (h : LogTest Z)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) :
    highHankelEnergy g h = (4 / Real.pi ^ 2 : ℂ) *
      ∫ t : ℝ in Ioi 0, sameSignContinuousEnergyDensity g h t := by
  rw [highHankelEnergy_eq_sears_full g h hY hZ,
    integral_eq_positive_pair (integrable_sameSignContinuousEnergyDensity g h hY hZ)]
  simp_rw [sameSignContinuousEnergyDensity_neg, ← two_mul]
  rw [integral_const_mul]
  ring

end

end Erdos287.KuznetsovRadial
