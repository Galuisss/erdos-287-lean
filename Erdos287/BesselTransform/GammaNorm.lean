import Erdos287.BesselTransform.Basic
import Mathlib.Analysis.Complex.Liouville

/-! Explicit native Gamma bounds and the reflection norm identity on the imaginary order line. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set
open scoped Topology

/-- The positive Gamma integral controls the complex Gamma function on every right half-plane. -/
lemma norm_Gamma_le_realGamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖(Real.exp (-u) : ℂ) * (u : ℂ) ^ (s - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hu]
      simp only [Complex.sub_re, Complex.one_re]

/-- Euler's reflection formula gives the exact Gamma modulus needed by DI. -/
theorem norm_Gamma_one_add_imag_sq {y : ℝ} (hy : y ≠ 0) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi * y / Real.sinh (Real.pi * y) := by
  have hz : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy) Complex.I_ne_zero
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by
    exact mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero hy)
  have hs' : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hsin : Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * Complex.I)) =
      (Real.sinh (Real.pi * y) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul]
  calc
    _ = Complex.Gamma (1 + (y : ℂ) * Complex.I) *
        Complex.Gamma (1 - (y : ℂ) * Complex.I) := by
      rw [← Complex.mul_conj', ← Complex.Gamma_conj]
      congr 2
      simp
      ring
    _ = ((y : ℂ) * Complex.I) * (Complex.Gamma ((y : ℂ) * Complex.I) *
        Complex.Gamma (1 - (y : ℂ) * Complex.I)) := by
      rw [add_comm 1, Complex.Gamma_add_one _ hz]
      ring
    _ = ((y : ℂ) * Complex.I) * ((Real.pi : ℂ) /
        Complex.sin ((Real.pi : ℂ) * ((y : ℂ) * Complex.I))) := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
    _ = _ := by
      rw [hsin]
      field_simp [hs', Complex.I_ne_zero]

lemma sinh_le_mul_exp (v : ℝ) : Real.sinh v ≤ v * Real.exp v := by
  rw [Real.sinh_eq]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * v)) (Real.exp_pos v).le
  have he : Real.exp (-2 * v) * Real.exp v = Real.exp (-v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  nlinarith

/-- A uniform exponential lower bound for the genuine Gamma modulus. -/
theorem exp_neg_le_norm_Gamma_one_add_imag_sq {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-Real.pi * y) ≤ ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hs : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (by positivity)
  rw [norm_Gamma_one_add_imag_sq hy0]
  apply (le_div_iff₀ hs).mpr
  have h := mul_le_mul_of_nonneg_right (sinh_le_mul_exp (Real.pi * y))
    (Real.exp_pos (-Real.pi * y)).le
  have he : Real.exp (Real.pi * y) * Real.exp (-Real.pi * y) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [mul_assoc, he, mul_one] at h
  nlinarith

lemma gamma_line_ball_realPart {y : ℝ} {s : ℂ}
    (hs : s ∈ Metric.closedBall (1 + (y : ℂ) * Complex.I) (1 / 4)) :
    (3 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 5 / 4 := by
  have hn : ‖s - (1 + (y : ℂ) * Complex.I)‖ ≤ (1 / 4 : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hr := (Complex.abs_re_le_norm (s - (1 + (y : ℂ) * Complex.I))).trans hn
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    zero_mul, sub_self, add_zero] at hr
  constructor <;> linarith [abs_le.mp hr |>.1, abs_le.mp hr |>.2]

/-- Cauchy's estimate gives a numerical derivative bound uniformly along `Re s = 1`. -/
theorem norm_deriv_Gamma_one_add_imag_le_eight (y : ℝ) :
    ‖deriv Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ≤ 8 := by
  have hd : DifferentiableOn ℂ Complex.Gamma
      (Metric.closedBall (1 + (y : ℂ) * Complex.I) (1 / 4)) := by
    intro s hs
    have hr := gamma_line_ball_realPart hs
    exact (Complex.hasDerivAt_Gamma_of_re_pos (by linarith [hr.1])).differentiableAt.differentiableWithinAt
  have hd' : DiffContOnCl ℂ Complex.Gamma (Metric.ball (1 + (y : ℂ) * Complex.I) (1 / 4)) :=
    (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (C := 2) (by norm_num : (0 : ℝ) < 1 / 4) hd' (fun s hs ↦ ?_)
  · norm_num at h ⊢
    exact h
  · have hr := gamma_line_ball_realPart (Metric.sphere_subset_closedBall hs)
    exact (norm_Gamma_le_realGamma (by linarith [hr.1])).trans
      (Gamma_le_two (by linarith [hr.1]) (by linarith [hr.2]))

end
end Erdos287.BesselTransform
