import Erdos287.RootDistributionReduction.ModerateTypeI.LongLogCutoff
import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem iteratedDeriv_real_log_succ (j : ℕ) (u : ℝ) :
    iteratedDeriv (j + 1) Real.log u = (-1 : ℝ) ^ j * j.factorial * u ^ (-1 - (j : ℤ)) := by
  rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv]

theorem real_log_normalized_derivative_bound {M u : ℝ} (hM : 0 ≤ M) (hu : 0 < u)
    (hMu : M ≤ 2 * u) (j : ℕ) (hj : j ≤ 30) :
    M ^ j * |iteratedDeriv j Real.log u| ≤ (2 : ℝ) ^ j * (30).factorial * (1 + |Real.log u|) := by
  cases j with
  | zero =>
    simp only [pow_zero, iteratedDeriv_zero, one_mul]
    have hfact : (1 : ℝ) ≤ (30).factorial := by norm_num
    nlinarith only [hfact, abs_nonneg (Real.log u)]
  | succ j =>
    have hratio : M / u ≤ 2 := (div_le_iff₀ hu).mpr hMu
    have hz : -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
    have hfact : (j.factorial : ℝ) ≤ (30).factorial := by exact_mod_cast Nat.factorial_le (show j ≤ 30 by omega)
    calc
      _ = (j.factorial : ℝ) * (M / u) ^ (j + 1) := by
        rw [iteratedDeriv_real_log_succ, abs_mul, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), hz,
          zpow_neg, zpow_natCast, abs_inv, abs_pow, abs_of_pos hu, div_pow]
        ring
      _ ≤ (30).factorial * (2 : ℝ) ^ (j + 1) :=
        mul_le_mul hfact (pow_le_pow_left₀ (div_nonneg hM hu.le) hratio _) (by positivity) (by positivity)
      _ ≤ _ := by
        have hp : 0 ≤ (2 : ℝ) ^ (j + 1) * (30).factorial := by positivity
        nlinarith only [hp, abs_nonneg (Real.log u)]

theorem typeILogLongCutoff_normalized_raw_bound (r j : ℕ) (hj : j ≤ 30) (hjr : 30 ≤ r + 1)
    {w M u : ℝ} (hw : 0 < w) (hM : 0 < M) (hu : 0 < u) (hMu : M ≤ 2 * u)
    (L R : ℝ) :
    M ^ j * |iteratedDeriv j (typeILogLongCutoff r w L R) u| ≤
      (30).factorial * (1 + |Real.log u|) * (2 + 8 * (r + 1 : ℝ) * M / w) ^ j := by
  have hl : ContDiffAt ℝ j Real.log u := Real.contDiffAt_log.mpr hu.ne'
  have hr : ContDiffAt ℝ j (typeILongCutoff r w L R) u :=
    (typeILongCutoff_contDiff r w L R).contDiffAt.of_le (by simp)
  change M ^ j * |iteratedDeriv j (Real.log * typeILongCutoff r w L R) u| ≤ _
  rw [iteratedDeriv_mul hl hr]
  calc
    _ ≤ M ^ j * ∑ i ∈ range (j + 1), |(j.choose i : ℝ) *
        iteratedDeriv i Real.log u * iteratedDeriv (j - i) (typeILongCutoff r w L R) u| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (M ^ i * |iteratedDeriv i Real.log u|) *
        (M ^ (j - i) * |iteratedDeriv (j - i) (typeILongCutoff r w L R) u|) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hp : M ^ j = M ^ i * M ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
      rw [hp]
      ring
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        ((2 : ℝ) ^ i * (30).factorial * (1 + |Real.log u|)) *
        (8 * (r + 1 : ℝ) * M / w) ^ (j - i) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (real_log_normalized_derivative_bound hM.le hu hMu i (hij.trans hj)) (Nat.cast_nonneg _))
        _ (by positivity) (by positivity)
      calc
        _ ≤ M ^ (j - i) * (8 * (r + 1 : ℝ) / w) ^ (j - i) :=
          mul_le_mul_of_nonneg_left (typeILongCutoff_derivative_bound r (j - i) (by omega) hw L R u) (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring
    _ = _ := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

end

end Erdos287.PairPrimeMoment
