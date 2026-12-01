import Erdos287.DoubleHeight.OrdinaryDiagonal
import Erdos287.DoubleHeight.WatsonTest

/-! The exact diagonal mass of the native compact Watson kernel. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped ContDiff

lemma cutoffWatsonSchwartz_diagonal {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (t : ℝ) :
    cutoffWatsonSchwartz hφ hl hD hcut !₂[t, t] =
      (1 / Real.pi ^ 2 : ℝ) • (Real.exp t • ((2 : ℝ) • φ (2 * Real.exp t))) := by
  rw [cutoffWatsonSchwartz_apply]
  simp only [cutoffWatsonLogKernel,
    Matrix.cons_val_zero, Matrix.cons_val_one, watsonLogP, watsonLogD,
    sub_self, zero_div, watsonCutoff_zero, mul_one]
  have he : (t + t) / 2 = t := by ring
  rw [he]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

theorem doubleDiagonal_cutoffWatson {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    doubleDiagonal (cutoffWatsonSchwartz hφ hl hD hcut) =
      (1 / Real.pi ^ 2 : ℝ) • ∫ P in Ioi (0 : ℝ), φ P := by
  rw [doubleDiagonal_eq_log]
  simp_rw [cutoffWatsonSchwartz_diagonal hφ hl hD hcut]
  rw [integral_smul, integral_comp_exp (fun a : ℝ => (2 : ℝ) • φ (2 * a)), integral_smul]
  congr 1
  simpa only [mul_zero] using integral_comp_mul_left_Ioi' φ 0 (by norm_num : (0 : ℝ) < 2)

end

end Erdos287.DoubleHeight
