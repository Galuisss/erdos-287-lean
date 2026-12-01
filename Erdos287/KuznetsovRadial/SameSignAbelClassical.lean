import Erdos287.KuznetsovRadial.SameSignAbelDerivative

/-! The genuine classical singular Abel inverse of the actual physical cosine source. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def abelSourceInverseDensity {Y : ℝ} (g : LogTest Y) (q t : ℝ) : ℂ :=
  (1 / Real.sqrt (q ^ 2 + t ^ 2)) • deriv (physicalCosineSource g) (Real.sqrt (q ^ 2 + t ^ 2))

lemma abelRowSourceDerivative_eq_inverseDensity {Y : ℝ} (g : LogTest Y) (q t : ℝ) :
    abelRowSourceDerivative g q t = q • abelSourceInverseDensity g q t := by
  rw [abelRowSourceDerivative, abelSourceInverseDensity, smul_smul]
  congr 1
  ring

theorem integrable_abelSourceInverseDensity {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) : Integrable (abelSourceInverseDensity g q) := by
  have hq0 : q ≠ 0 := (lt_trans zero_lt_one hq).ne'
  have hi := (hasDerivAt_twiceAbelSource_integral g hY hq).1.smul (1 / q : ℝ)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    dsimp only [Pi.smul_apply]
    rw [abelRowSourceDerivative_eq_inverseDensity, smul_smul]
    simp only [one_div, inv_mul_cancel₀ hq0, one_smul])

theorem hankelSourceTransform_inverseDerivativeWhole {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(1 / Real.pi : ℂ) * ∫ t : ℝ, abelSourceInverseDensity g q t := by
  have hh := hankelSourceTransform_abel_derivative_integral g hY hq
  have he : abelRowSourceDerivative g q = fun t : ℝ => q • abelSourceInverseDensity g q t :=
    funext (abelRowSourceDerivative_eq_inverseDensity g q)
  rw [he, integral_smul, Complex.real_smul] at hh
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun z : ℂ => -(1 / ((Real.pi : ℂ) * (q : ℂ))) * z) hh
  convert! hmul using 1 <;> field_simp <;> ring

lemma abelSourceInverseDensity_neg {Y : ℝ} (g : LogTest Y) (q t : ℝ) :
    abelSourceInverseDensity g q (-t) = abelSourceInverseDensity g q t := by
  simp only [abelSourceInverseDensity, neg_sq]

lemma integral_abelSourceInverseDensity_positive {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    (∫ t : ℝ, abelSourceInverseDensity g q t) = 2 * ∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q t := by
  have hi := integrable_abelSourceInverseDensity g hY hq
  have hn : (∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q (-t)) =
      ∫ t : ℝ in Iic 0, abelSourceInverseDensity g q t := by
    simpa only [neg_zero] using integral_comp_neg_Ioi 0 (abelSourceInverseDensity g q)
  simp only [abelSourceInverseDensity_neg] at hn
  have hh := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [← hn] at hh
  linear_combination -hh

lemma integral_abelSourceInverseDensity_change {Y : ℝ} (g : LogTest Y) {q : ℝ} (hq : 0 < q) :
    (∫ t : ℝ in Ioi 0, abelSourceInverseDensity g q t) =
      ∫ s : ℝ in Ioi q, (1 / Real.sqrt (s ^ 2 - q ^ 2)) • deriv (physicalCosineSource g) s := by
  have hh := integral_abelSquareRadius hq (fun s : ℝ => (1 / s) • deriv (physicalCosineSource g) s)
  calc
    _ = ∫ s : ℝ in Ioi q, (s / abelSquareRadius q s) • ((1 / s) • deriv (physicalCosineSource g) s) := hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      dsimp only
      rw [smul_smul]
      congr 1
      have hs0 : s ≠ 0 := (hq.trans hs).ne'
      have hrad : abelSquareRadius q s ≠ 0 := (abelSquareRadius_pos hq hs).ne'
      change (s / abelSquareRadius q s) * (1 / s) = 1 / abelSquareRadius q s
      field_simp

/-- Exact high-radius Abel inversion, with the actual derivative of the actual cosine source. -/
theorem hankelSourceTransform_classical_abel_inverse {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {q : ℝ} (hq : 1 < q) :
    hankelSourceTransform g q = -(2 / Real.pi : ℂ) *
      ∫ s : ℝ in Ioi q, (1 / Real.sqrt (s ^ 2 - q ^ 2)) • deriv (physicalCosineSource g) s := by
  rw [hankelSourceTransform_inverseDerivativeWhole g hY hq,
    integral_abelSourceInverseDensity_positive g hY hq,
    integral_abelSourceInverseDensity_change g (lt_trans zero_lt_one hq)]
  ring

end

end Erdos287.KuznetsovRadial
