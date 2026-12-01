import Erdos287.Perron.Contour
import Erdos287.Perron.Kernel

/-! Explicit bounds and contour shift for the smoothed inverse L-function. -/

noncomputable section

open Complex Real MeasureTheory Set Metric Filter Topology

namespace Erdos287.Perron

private lemma cancel_kernel_powers (a b c d : ℝ) (ha : a ≠ 0) :
    b * (2 * c * a ^ 280) * 2 * (d ^ 400 / a ^ 400) =
      (4 * b * c * d ^ 400) / a ^ 120 := by
  rw [show a ^ 400 = a ^ 280 * a ^ 120 by rw [← pow_add]]
  field_simp
  ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A common integrable majorant for the smoothed Perron integrand. -/
theorem norm_moebiusIntegrand_le (hχ : χ ≠ 1) {x h : ℝ} {s : ℂ}
    (hx : 0 < x) (hh : 0 < h) (hh1 : h ≤ 1)
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖moebiusIntegrand χ x h s‖ ≤
      (4 * x ^ s.re * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400) / (1 + s.im ^ 2) := by
  let a : ℝ := 1 + |s.im|
  let Q : ℝ := (5000 * (q : ℝ)) ^ 140
  let K : ℝ := 32 / h
  have ha : 0 < a := by dsimp [a]; positivity
  have hspos : 0 < ‖s‖ := (by linarith : (0 : ℝ) < s.re).trans_le (re_le_norm s)
  have hs_inv : ‖s‖⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hspos]
    linarith [re_le_norm s]
  have hL : ‖χ.LFunction s‖⁻¹ ≤ 2 * Q * a ^ 280 := by
    simpa only [norm_inv] using SmallConductor.norm_inv_LFunction_strip χ hχ hlo hhi
  have hK : ‖boxKernel h s ^ 400‖ ≤ K ^ 400 / a ^ 400 :=
    norm_boxKernel_pow_le hh hh1 hlo hhi 400
  have hnorm : ‖moebiusIntegrand χ x h s‖ ≤
      x ^ s.re * (2 * Q * a ^ 280) * 2 * (K ^ 400 / a ^ 400) := by
    simp only [moebiusIntegrand, div_eq_mul_inv, norm_mul, norm_inv,
      norm_cpow_eq_rpow_re_of_pos hx]
    gcongr
    simpa [div_eq_mul_inv] using hK
  have hcanc := cancel_kernel_powers a (x ^ s.re) Q K ha.ne'
  rw [hcanc] at hnorm
  apply hnorm.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg s.im]
  have hpow : a ^ 2 ≤ a ^ 120 := pow_le_pow_right₀ ha1 (by norm_num)
  apply le_trans _ hpow
  dsimp [a]
  nlinarith only [abs_nonneg s.im, sq_abs s.im]

/-- The inverse L-function Perron integrand is holomorphic on the contour strip. -/
lemma differentiableAt_moebiusIntegrand (hχ : χ ≠ 1) {x h : ℝ} {s : ℂ}
    (hx : 0 < x) (hh : 0 < h) (hs : (7 / 8 : ℝ) < s.re) :
    DifferentiableAt ℂ (moebiusIntegrand χ x h) s := by
  have hnz : χ.LFunction s ≠ 0 :=
    Erdos287.LFunction_ne_zero_of_seven_eighths_lt_re χ hs (Or.inl hχ)
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  unfold moebiusIntegrand
  exact (((differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hx.ne'))).mul
    ((χ.differentiable_LFunction hχ s).inv hnz)).div differentiableAt_id hs0).mul
      ((differentiableAt_boxKernel hh.ne' hs0).pow _)

/-- Absolute convergence of each vertical contour integral in the strip. -/
theorem integrable_moebiusIntegrand (hχ : χ ≠ 1) {x h σ : ℝ}
    (hx : 0 < x) (hh : 0 < h) (hh1 : h ≤ 1)
    (hlo : (15 / 16 : ℝ) ≤ σ) (hhi : σ ≤ 2) :
    Integrable (fun t : ℝ ↦ moebiusIntegrand χ x h (σ + t * I)) := by
  have hcont : Continuous (fun t : ℝ ↦ moebiusIntegrand χ x h (σ + t * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (differentiableAt_moebiusIntegrand χ hχ hx hh
      (by simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; linarith)).continuousAt.comp
      (by fun_prop)
  apply (integrable_inv_one_add_sq.const_mul
    (4 * x ^ σ * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simpa [div_eq_mul_inv] using norm_moebiusIntegrand_le χ hχ hx hh hh1
    (s := (σ : ℂ) + t * I) (by simpa) (by simpa)

/-- An explicit bound on the shifted line at `15/16`. -/
theorem norm_verticalIntegral_moebiusIntegrand_le (hχ : χ ≠ 1) {x h : ℝ}
    (hx : 0 < x) (hh : 0 < h) (hh1 : h ≤ 1) :
    ‖verticalIntegral (moebiusIntegrand χ x h) (15 / 16)‖ ≤
      2 * x ^ (15 / 16 : ℝ) * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400 := by
  have hmajor (t : ℝ) : ‖moebiusIntegrand χ x h ((15 / 16 : ℂ) + t * I)‖ ≤
      (4 * x ^ (15 / 16 : ℝ) * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400) / (1 + t ^ 2) := by
    simpa using (norm_moebiusIntegrand_le (s := (15 / 16 : ℂ) + t * I)
      χ hχ hx hh hh1 (by norm_num) (by norm_num))
  have hBound := norm_verticalIntegral_le (f := moebiusIntegrand χ x h)
    (σ := (15 / 16 : ℝ))
    (C := 4 * x ^ (15 / 16 : ℝ) * (5000 * (q : ℝ)) ^ 140 * (32 / h) ^ 400) (fun t ↦ by simpa using hmajor t)
  convert hBound using 1; ring

end Erdos287.Perron
