module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic

/-! The exact positive rational angular integral behind the native J₀ Laplace kernel. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

theorem integral_arctan_coordinates (f : ℝ → ℝ) :
    (∫ θ : ℝ in (-(Real.pi / 2))..(Real.pi / 2), f θ) =
      ∫ t : ℝ, (1 / (1 + t ^ 2)) * f (Real.arctan t) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  have hh := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    Real.arctan_injective.injOn f
  rw [image_univ, Real.range_arctan, setIntegral_univ] at hh
  rw [hh]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by
    dsimp only
    rw [abs_of_pos (by positivity : 0 < 1 / (1 + t ^ 2))]
    rfl)

/-- Complete native rational angular integral, with positive real Laplace parameter. -/
theorem integral_angular_laplace_cos {a : ℝ} (ha : 0 < a) (q : ℝ) :
    (∫ θ : ℝ in 0..Real.pi, a / (a ^ 2 + q ^ 2 * (Real.cos θ) ^ 2)) =
      Real.pi / Real.sqrt (a ^ 2 + q ^ 2) := by
  let f : ℝ → ℝ := fun θ => a / (a ^ 2 + q ^ 2 * (Real.cos θ) ^ 2)
  let b := Real.sqrt (a ^ 2 + q ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ha, sq_nonneg q])
  have hb2 : b ^ 2 = a ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hp : Function.Periodic f Real.pi := by
    intro θ
    simp only [f, Real.cos_add_pi, neg_sq]
  have hper := hp.intervalIntegral_add_eq (-(Real.pi / 2)) 0
  rw [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at hper
  change (∫ θ : ℝ in 0..Real.pi, f θ) = Real.pi / b
  rw [← hper, integral_arctan_coordinates]
  have he (t : ℝ) : (1 / (1 + t ^ 2)) * f (Real.arctan t) =
      (a / b ^ 2) * (1 + (a / b * t) ^ 2)⁻¹ := by
    dsimp only [f]
    rw [Real.cos_sq_arctan]
    have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hden : a ^ 2 + q ^ 2 / (1 + t ^ 2) ≠ 0 := by positivity
    have hden2 : (1 + (a / b * t) ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [ht, hden, hden2, hb.ne']
    nlinarith [hb2]
  simp_rw [he]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_of_pos (div_pos ha hb)]
  field_simp
  <;> ring

end

end Erdos287.KuznetsovRadial
