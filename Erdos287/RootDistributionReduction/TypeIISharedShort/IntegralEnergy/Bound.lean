import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Erdos287.PairPrimeMoment

noncomputable section

open MeasureTheory

theorem typeIIShared_integral_norm_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ)
    (F : α → ℂ) {B : ℝ} (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ^ 2 ≤ w x ^ 2 * B) :
    ‖∫ x, F x ∂μ‖ ^ 2 ≤ (∫ x, w x ∂μ) ^ 2 * B := by
  have hpoint (x : α) : ‖F x‖ ≤ w x * Real.sqrt B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hw x) (Real.sqrt_nonneg _))).mp
    simpa only [mul_pow, Real.sq_sqrt hB] using hF x
  have hint : ‖∫ x, F x ∂μ‖ ≤ (∫ x, w x ∂μ) * Real.sqrt B := by
    apply (norm_integral_le_integral_norm F).trans
    have h := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ norm_nonneg (F x))
      (hwi.mul_const (Real.sqrt B)) (Filter.Eventually.of_forall hpoint)
    simpa only [integral_mul_const] using h
  have hp := pow_le_pow_left₀ (norm_nonneg _) hint 2
  simpa only [mul_pow, Real.sq_sqrt hB] using hp

end
end Erdos287.PairPrimeMoment
