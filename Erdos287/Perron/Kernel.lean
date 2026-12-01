import Erdos287.SmallConductor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The multiplicative box average and its explicit vertical decay. -/

noncomputable section

open Complex Real MeasureTheory Set

namespace Erdos287.Perron

/-- The Mellin multiplier for averaging the endpoint over `x exp(h u)`, `0 ≤ u ≤ 1`. -/
def boxKernel (h : ℝ) (s : ℂ) : ℂ := (Complex.exp (h * s) - 1) / (h * s)

lemma boxKernel_eq_integral {h : ℝ} {s : ℂ} (hh : h ≠ 0) (hs : s ≠ 0) :
    boxKernel h s = ∫ u in (0 : ℝ)..1, Complex.exp ((h * s) * u) := by
  rw [integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr hh) hs)]
  simp [boxKernel]

lemma differentiableAt_boxKernel {h : ℝ} {s : ℂ} (hh : h ≠ 0) (hs : s ≠ 0) :
    DifferentiableAt ℂ (boxKernel h) s := by
  unfold boxKernel
  fun_prop (disch := exact mul_ne_zero (ofReal_ne_zero.mpr hh) hs)

/-- One box average gains one power of vertical decay. -/
theorem norm_boxKernel_le {h : ℝ} {s : ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖boxKernel h s‖ ≤ (32 / h) / (1 + |s.im|) := by
  have hspos : 0 < ‖s‖ := (by linarith : (0 : ℝ) < s.re).trans_le (re_le_norm s)
  have hsmall : (h * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
  have hnum : ‖Complex.exp (h * s) - 1‖ ≤ 10 := by
    calc _ ≤ ‖Complex.exp (h * s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
         _ ≤ Real.exp 2 + 1 := by rw [norm_exp, norm_one]; gcongr
         _ ≤ 10 := by linarith
  have hdenom : 1 + |s.im| ≤ 3 * ‖s‖ := by
    have hre := re_le_norm s
    have him := abs_im_le_norm s
    linarith
  rw [boxKernel, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hh.le]
  apply (div_le_iff₀ (mul_pos hh hspos)).mpr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + |s.im|)]
  have hc : ‖Complex.exp (h * s) - 1‖ * (1 + |s.im|) ≤ 30 * ‖s‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 1 + |s.im| by positivity)]
  have heq : (32 / h) * (h * ‖s‖) = 32 * ‖s‖ := by field_simp
  rw [heq]
  linarith

/-- The four-hundred-fold average gives the required decay. -/
theorem norm_boxKernel_pow_le {h : ℝ} {s : ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hlo : (15 / 16 : ℝ) ≤ s.re) (hhi : s.re ≤ 2) (m : ℕ) :
    ‖boxKernel h s ^ m‖ ≤ (32 / h) ^ m / (1 + |s.im|) ^ m := by
  rw [norm_pow, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_boxKernel_le hh hh1 hlo hhi) _

/-- The concrete smoothed Perron integrand for the Möbius twist. -/
def moebiusIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x h : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s * (χ.LFunction s)⁻¹ / s * boxKernel h s ^ 400

end Erdos287.Perron
