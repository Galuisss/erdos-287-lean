import Erdos287.BesselTransform.Basic

/-! The actual DI (1.21) transform and its explicit factorial bound. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries MeasureTheory Set
open scoped Topology

lemma norm_besselJ_nat_small {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (n : ℕ) :
    ‖Complex.besselJ (n : ℂ) x‖ ≤ 2 * (1 / 100 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hz : -(1 / 4 : ℝ) ≤ (n : ℂ).re := by
    simp only [Complex.natCast_re]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hR : ‖1 + R x (n : ℂ)‖ ≤ 2 := by
    have h := (norm_add_le (1 : ℂ) (R x n)).trans (add_le_add le_rfl (norm_R_le hx.le hx' hz))
    norm_num only [norm_one] at h
    have hs := small_argument_sq hx.le hx'
    linarith
  have hpow : (x / 2) ^ n ≤ (1 / 100 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  rw [besselJ_eq hz, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    norm_mul, norm_div, norm_pow, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx, Complex.norm_natCast]
  calc
    _ ≤ ((1 / 100 : ℝ) ^ n / (n.factorial : ℝ)) * 2 := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hpow (by positivity)
      · exact hR
      · positivity
      · positivity
    _ = _ := by ring

/-- The exact holomorphic transform from DI (1.21). -/
def holomorphicTransform (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.besselJ (n : ℂ) x * (g x / (x : ℂ))

lemma holomorphicTransform_eq_logIntegral {Y : ℝ} (g : LogTest Y) (n : ℕ) :
    holomorphicTransform g.physical n =
      ∫ u : ℝ, Complex.besselJ (n : ℂ) (Real.exp u) * g.profile u := by
  unfold holomorphicTransform
  calc
    _ = ∫ x in Ioi (0 : ℝ), x⁻¹ •
        (Complex.besselJ (n : ℂ) (Real.exp (Real.log x)) * g.profile (Real.log x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hxp : 0 < x := hx
      simp only [LogTest.physical, ite_eq_left hxp, Real.exp_log hxp, Algebra.smul_def]
      push_cast
      ring_nf; rfl
    _ = _ := by
      convert! integral_comp_log_Ioi_zero (fun u ↦ Complex.besselJ (n : ℂ) (Real.exp u) * g.profile u) using 1

/-- The source's explicit regular-transform bound, with native J and the actual L¹ budget. -/
theorem holomorphicTransform_upper {Y : ℝ} (g : LogTest Y) (n : ℕ) :
    ‖holomorphicTransform g.physical n‖ ≤
      2 * derivativeBudget g * (1 / 100 : ℝ) ^ n / (n.factorial : ℝ) := by
  let C : ℝ := 2 * (1 / 100 : ℝ) ^ n / (n.factorial : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [holomorphicTransform_eq_logIntegral]
  calc
    _ ≤ ∫ u : ℝ, C * ‖g.profile u‖ := by
      apply norm_integral_le_of_norm_le (g.integrable.norm.const_mul C)
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp [hu]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_besselJ_nat_small (Real.exp_pos u) (g.window u hu).2.2 n)
          (norm_nonneg _)
    _ = C * ∫ u : ℝ, ‖g.profile u‖ := integral_const_mul _ _
    _ ≤ C * derivativeBudget g := mul_le_mul_of_nonneg_left (integral_norm_le_derivativeBudget g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.BesselTransform
