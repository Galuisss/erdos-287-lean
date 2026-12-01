import Erdos287.RootDistributionReduction.ModerateTypeI.JointSchwartz
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped ContDiff

theorem averagedCutoff_log_derivative_bound (r j : ℕ) (hj : j ≤ r + 1)
    (a b t T : ℝ) (hT : 0 ≤ T) (ha : |a * Real.exp t| ≤ T) :
    |iteratedDeriv j (fun s ↦ KernelIntegrals.averagedCutoff r (a * Real.exp s + b)) t| ≤
      (j.factorial : ℝ) * (4 * (r + 1 : ℝ)) ^ j * (1 + T) ^ j := by
  let F := fun s : ℝ ↦ a * Real.exp s + b
  let G := KernelIntegrals.averagedCutoff r
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul Real.contDiff_exp).add contDiff_const
  have hG : ContDiff ℝ ∞ G := KernelIntegrals.averagedCutoff_contDiff r
  have hf (i : ℕ) (hi : 1 ≤ i) : iteratedDeriv i F t = a * Real.exp t := by
    have he : F = fun s ↦ b + a * Real.exp s := by funext s; dsimp only [F]; ring
    rw [he, iteratedDeriv_const_add (by omega) b,
      iteratedDeriv_const_mul a (Real.contDiff_exp.of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt,
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have hc (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i G (F t)‖ ≤ (4 * (r + 1 : ℝ)) ^ j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    apply (KernelIntegrals.averagedCutoff_derivative_bound r i (hi.trans hj) _).trans
    rw [show (4 * (r : ℝ) + 4) = 4 * (r + 1 : ℝ) by ring]
    exact pow_le_pow_right₀ (by have hr := Nat.cast_nonneg (α := ℝ) r; linarith) hi
  have hd (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i F t‖ ≤ (1 + T) ^ i := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hf i hi, Real.norm_eq_abs]
    exact ha.trans ((by linarith : T ≤ 1 + T).trans (le_self_pow₀ (by linarith) (by omega)))
  have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hG hF (by simp : (j : ℕ∞ω) ≤ ∞) t hc hd
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hh
  exact hh

theorem typeILongCutoff_log_derivative_bound (r j : ℕ) (hj : j ≤ 30) (hjr : 30 ≤ r + 1)
    {w : ℝ} (hw : 0 < w) (L R t : ℝ) :
    |iteratedDeriv j (fun s ↦ typeILongCutoff r w L R (Real.exp s)) t| ≤
      ((30).factorial : ℝ) ^ 2 * (8 * (r + 1 : ℝ) * (1 + Real.exp t / w)) ^ j := by
  let f := fun s ↦ KernelIntegrals.averagedCutoff r ((L + w - Real.exp s) / w)
  let g := fun s ↦ KernelIntegrals.averagedCutoff r ((Real.exp s - (R - w)) / w)
  have hf : ContDiff ℝ j f :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp ((contDiff_const.sub Real.contDiff_exp).div_const w)).of_le (by simp)
  have hg : ContDiff ℝ j g :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp ((Real.contDiff_exp.sub contDiff_const).div_const w)).of_le (by simp)
  have hfb (i : ℕ) (hi : i ≤ j) :
      |iteratedDeriv i f t| ≤ ((30).factorial : ℝ) * (4 * (r + 1 : ℝ) * (1 + Real.exp t / w)) ^ i := by
    have he : f = fun s ↦ KernelIntegrals.averagedCutoff r ((-w⁻¹) * Real.exp s + (L + w) / w) := by
      funext s; dsimp only [f]; congr 1; ring
    rw [he]
    apply (averagedCutoff_log_derivative_bound r i (hi.trans (hj.trans hjr)) _ _ t (Real.exp t / w)
      (by positivity) (by simp only [abs_mul, abs_neg, abs_inv, abs_of_pos hw,
        abs_of_pos (Real.exp_pos _), div_eq_mul_inv, mul_comm, le_refl])).trans
    calc
      _ ≤ ((30).factorial : ℝ) * (4 * (r + 1 : ℝ)) ^ i * (1 + Real.exp t / w) ^ i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (hi.trans hj)) (by positivity)) (by positivity)
      _ = _ := by simp only [mul_pow]; ring
  have hgb (i : ℕ) (hi : i ≤ j) :
      |iteratedDeriv i g t| ≤ ((30).factorial : ℝ) * (4 * (r + 1 : ℝ) * (1 + Real.exp t / w)) ^ i := by
    have he : g = fun s ↦ KernelIntegrals.averagedCutoff r (w⁻¹ * Real.exp s - (R - w) / w) := by
      funext s; dsimp only [g]; congr 1; ring
    rw [he]
    apply (averagedCutoff_log_derivative_bound r i (hi.trans (hj.trans hjr)) _ _ t (Real.exp t / w)
      (by positivity) (by simp only [abs_mul, abs_inv, abs_of_pos hw,
        abs_of_pos (Real.exp_pos _), div_eq_mul_inv, mul_comm, le_refl])).trans
    calc
      _ ≤ ((30).factorial : ℝ) * (4 * (r + 1 : ℝ)) ^ i * (1 + Real.exp t / w) ^ i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (hi.trans hj)) (by positivity)) (by positivity)
      _ = _ := by simp only [mul_pow]; ring
  change |iteratedDeriv j (f * g) t| ≤ _
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  calc
    _ ≤ ∑ i ∈ range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j - i) g t| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (((30).factorial : ℝ) * (4 * (r + 1 : ℝ) * (1 + Real.exp t / w)) ^ i) *
        (((30).factorial : ℝ) * (4 * (r + 1 : ℝ) * (1 + Real.exp t / w)) ^ (j - i)) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i hij) (Nat.cast_nonneg _))
        (hgb (j - i) (by omega)) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show 8 * (r + 1 : ℝ) * (1 + Real.exp t / w) =
        4 * (r + 1 : ℝ) * (1 + Real.exp t / w) + 4 * (r + 1 : ℝ) * (1 + Real.exp t / w) by ring,
        add_pow, mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

end

end Erdos287.PairPrimeMoment
