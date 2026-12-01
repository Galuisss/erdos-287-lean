import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite vector-valued Abel summation with the exact logarithmic twist budget. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Finset

theorem norm_sum_range_smul_le_variation {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a : ℕ → ℂ) (v : ℕ → H) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ k ≤ n, ‖∑ i ∈ range k, v i‖ ≤ B)
    (ha : ∀ i, ‖a i‖ = 1) :
    ‖∑ i ∈ range n, a i • v i‖ ≤
      (1 + ∑ i ∈ range (n - 1), ‖a (i + 1) - a i‖) * B := by
  rw [sum_range_by_parts]
  calc
    _ ≤ ‖a (n - 1) • ∑ i ∈ range n, v i‖ +
        ‖∑ i ∈ range (n - 1), (a (i + 1) - a i) • ∑ j ∈ range (i + 1), v j‖ :=
      norm_sub_le _ _
    _ ≤ B + ∑ i ∈ range (n - 1), ‖a (i + 1) - a i‖ * B := by
      apply add_le_add
      · simpa only [norm_smul, ha, one_mul] using hpartial n le_rfl
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hpartial (i + 1) (by have := mem_range.mp hi; omega))
          (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

def unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by
  simp [unitPhase, Complex.norm_exp, Complex.mul_re]

theorem norm_unitPhase_sub_le (x y : ℝ) : ‖unitPhase x - unitPhase y‖ ≤ |x - y| := by
  have he : unitPhase x - unitPhase y = unitPhase y * (unitPhase (x - y) - 1) := by
    rw [mul_sub, mul_one]
    unfold unitPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, norm_mul, unitPhase_norm, one_mul]
  simpa only [unitPhase, Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

def logPhase (t x : ℝ) : ℂ := unitPhase (t * Real.log x)

theorem logPhase_norm (t x : ℝ) : ‖logPhase t x‖ = 1 := unitPhase_norm _

theorem norm_logPhase_sub_le (t : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖logPhase t y - logPhase t x‖ ≤ |t| * (Real.log y - Real.log x) := by
  have hlog := Real.log_le_log hx hxy
  have h := norm_unitPhase_sub_le (t * Real.log y) (t * Real.log x)
  simpa only [logPhase, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlog)] using h

theorem sum_range_step (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem logPhase_variation_le (t : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hlen : a + ((n - 1 : ℕ) : ℝ) ≤ 2 * a) :
    (∑ i ∈ range (n - 1), ‖logPhase t (a + (i + 1 : ℕ)) - logPhase t (a + i)‖) ≤
      |t| * Real.log 2 := by
  calc
    _ ≤ ∑ i ∈ range (n - 1), |t| * (Real.log (a + (i + 1 : ℕ)) - Real.log (a + i)) := by
      apply sum_le_sum
      intro i hi
      apply norm_logPhase_sub_le t (by positivity)
      push_cast
      linarith
    _ = |t| * (Real.log (a + ((n - 1 : ℕ) : ℝ)) - Real.log a) := by
      rw [← mul_sum, sum_range_step (fun i => Real.log (a + i))]
      simp
    _ ≤ |t| * Real.log 2 := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hx : 0 < a + ((n - 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hx.ne' ha.ne']
      exact Real.log_le_log (div_pos hx ha) ((div_le_iff₀ ha).mpr hlen)

theorem norm_sum_range_logPhase_smul_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (v : ℕ → H) (t : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hlen : a + ((n - 1 : ℕ) : ℝ) ≤ 2 * a) {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ k ≤ n, ‖∑ i ∈ range k, v i‖ ≤ B) :
    ‖∑ i ∈ range n, logPhase t (a + i) • v i‖ ≤ (1 + |t| * Real.log 2) * B := by
  have h := norm_sum_range_smul_le_variation (fun i => logPhase t (a + i)) v n hB hpartial
    (fun i => logPhase_norm _ _)
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (logPhase_variation_le t ha n hlen)) hB)

end
end Erdos287.ClassicalDI.IntervalMean
