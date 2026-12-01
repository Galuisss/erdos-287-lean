import Erdos287.ClassicalDI.KernelData.Integrals.SmoothGrid
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

namespace Erdos287.ClassicalDI.KernelData.Integrals

noncomputable section

open Erdos287.KernelIntegrals

variable [Profile]

open Set

theorem xi_derivative_bound (i j : ℕ) (hj : j ≤ kernelDerivativeOrder + 1) (x : ℝ) :
    |iteratedDeriv j (xi i) x| ≤ 2 * (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by
  cases i with
  | zero =>
    have hp : 0 ≤ (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by positivity
    exact (chi_derivative_bound j hj x).trans (by linarith)
  | succ i =>
    have hf : ContDiffAt ℝ j (fun y : ℝ ↦ chi (y - ((i : ℝ) + 1))) x :=
      (chi_contDiff.comp (show ContDiff ℝ (j : ℕ∞) (fun y : ℝ ↦ y - ((i : ℝ) + 1)) by fun_prop)).contDiffAt
    have hg : ContDiffAt ℝ j (fun y : ℝ ↦ chi (y - i)) x :=
      (chi_contDiff.comp (show ContDiff ℝ (j : ℕ∞) (fun y : ℝ ↦ y - i) by fun_prop)).contDiffAt
    change |iteratedDeriv j (fun y : ℝ ↦ chi (y - ((i : ℝ) + 1)) - chi (y - i)) x| ≤ _
    rw [iteratedDeriv_fun_sub hf hg, iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
    calc
      _ ≤ |iteratedDeriv j chi (x - ((i : ℝ) + 1))| + |iteratedDeriv j chi (x - i)| := abs_sub _ _
      _ ≤ _ := by linarith [chi_derivative_bound j hj (x - ((i : ℝ) + 1)), chi_derivative_bound j hj (x - i)]

theorem g_iteratedDeriv (j : ℕ) (y : ℝ) :
    iteratedDeriv j g y = (-1 : ℝ) ^ j * (j.factorial : ℝ) * (1 + y) ^ (-1 - (j : ℤ)) := by
  have h := iteratedDerivWithin_one_div (𝕜 := ℝ) j isOpen_univ (mem_univ (1 + y))
  rw [iteratedDerivWithin_univ] at h
  have heq : g = fun y : ℝ ↦ (fun x : ℝ ↦ 1 / x) (1 + y) := rfl
  rw [heq, iteratedDeriv_comp_const_add]
  exact h

theorem g_derivative_bound (j : ℕ) {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |iteratedDeriv j g y| ≤ 2 ^ (j + 1) * (j.factorial : ℝ) := by
  rw [g_iteratedDeriv]
  have hp : 0 < 1 + y := by linarith
  have hfactor : (0 : ℝ) ≤ j.factorial := by positivity
  have hz : (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) := by omega
  rw [hz, zpow_neg, zpow_natCast]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hfactor,
    abs_inv, abs_of_pos (pow_pos hp _)]
  have hi : (1 + y)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  have hb := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi (j + 1)
  rw [inv_pow] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb hfactor]

theorem gridFactor_derivative_bound (i j : ℕ) (hj : j ≤ kernelDerivativeOrder + 1)
    {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |iteratedDeriv j (fun x ↦ xi i x * g x) y| ≤
      2 ^ (2 * j + 2) * (j.factorial : ℝ) * (4 * (kernelDerivativeOrder : ℝ) + 4) ^ j := by
  let B : ℝ := 4 * (kernelDerivativeOrder : ℝ) + 4
  have hB : 1 ≤ B := by
    have hr : 0 ≤ (kernelDerivativeOrder : ℝ) := by positivity
    unfold B
    linarith
  have hxi : ContDiffAt ℝ j (xi i) y := (xi_contDiff i (n := j)).contDiffAt
  have hg : ContDiffAt ℝ j g y := by
    unfold g
    apply contDiffAt_const.div (contDiffAt_const.add contDiffAt_id)
    have hp : 0 < 1 + y := by linarith
    exact ne_of_gt hp
  have hterm : ∀ l ∈ Finset.range (j + 1),
      |(j.choose l : ℝ) * iteratedDeriv l (xi i) y * iteratedDeriv (j - l) g y| ≤
        (j.choose l : ℝ) * ((2 * B ^ j) * (2 ^ (j + 1) * (j.factorial : ℝ))) := by
    intro l hl
    have hlj : l ≤ j := by have := Finset.mem_range.mp hl; omega
    have hxl : |iteratedDeriv l (xi i) y| ≤ 2 * B ^ j :=
      (xi_derivative_bound i l (by omega) y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hlj) (by norm_num))
    have hgl : |iteratedDeriv (j - l) g y| ≤ 2 ^ (j + 1) * (j.factorial : ℝ) := by
      apply (g_derivative_bound (j - l) hy).trans
      apply mul_le_mul
      · exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      · exact_mod_cast Nat.factorial_le (show j - l ≤ j by omega)
      · positivity
      · positivity
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ = (j.choose l : ℝ) * (|iteratedDeriv l (xi i) y| * |iteratedDeriv (j - l) g y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hxl hgl (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  change |iteratedDeriv j (xi i * g) y| ≤ _
  rw [iteratedDeriv_mul hxi hg]
  calc
    _ ≤ ∑ l ∈ Finset.range (j + 1),
        |(j.choose l : ℝ) * iteratedDeriv l (xi i) y * iteratedDeriv (j - l) g y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * ((2 * B ^ j) * (2 ^ (j + 1) * (j.factorial : ℝ))) :=
      Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ j * ((2 * B ^ j) * (2 ^ (j + 1) * (j.factorial : ℝ))) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ = _ := by
      change _ = 2 ^ (2 * j + 2) * (j.factorial : ℝ) * B ^ j
      rw [show 2 * j + 2 = j + (j + 1) + 1 by omega, pow_succ, pow_add]
      ring

end

end Erdos287.ClassicalDI.KernelData.Integrals
