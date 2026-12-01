import Erdos287.RootDistributionReduction.ModerateTypeI.HighLogDerivatives
import Erdos287.RootDistributionReduction.ModerateTypeI.JointBoundary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeILongCutoff_product_derivative_bound (r j : ℕ) (hj : j ≤ r + 1)
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (X Y u v : ℝ) :
    M ^ j * |iteratedDeriv j (fun x ↦ typeILongCutoff r w X Y (x * v)) u| ≤
      (8 * (r + 1 : ℝ) * M * |v| / w) ^ j := by
  have hc : ContDiff ℝ j (typeILongCutoff r w X Y) := (typeILongCutoff_contDiff r w X Y).of_le (by simp)
  have he : (fun x ↦ typeILongCutoff r w X Y (x * v)) = fun x ↦ typeILongCutoff r w X Y (v * x) := by
    funext x; rw [mul_comm x v]
  rw [he, iteratedDeriv_comp_const_mul hc, abs_mul, abs_pow]
  calc
    _ ≤ M ^ j * (|v| ^ j * (8 * (r + 1 : ℝ) / w) ^ j) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (typeILongCutoff_derivative_bound r j hj hw X Y (v * u)) (by positivity)) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; congr 1; ring

def typeILogJointCutoff (r : ℕ) (wM wX L R X Y u v : ℝ) : ℝ :=
  typeILogLongCutoff r wM L R u * typeILongCutoff r wX X Y (u * v)

theorem typeIJointCutoff_normalized_raw_bound (r j : ℕ) (hj : j ≤ r + 1)
    {wM wX M : ℝ} (hwM : 0 < wM) (hwX : 0 < wX) (hM : 0 ≤ M)
    (L R X Y u v : ℝ) :
    M ^ j * |iteratedDeriv j (fun x ↦ typeIJointCutoff r wM wX L R X Y x v) u| ≤
      (8 * (r + 1 : ℝ) * M / wM + 8 * (r + 1 : ℝ) * M * |v| / wX) ^ j := by
  have hl : ContDiffAt ℝ j (typeILongCutoff r wM L R) u :=
    (typeILongCutoff_contDiff r wM L R).contDiffAt.of_le (by simp)
  have hr : ContDiffAt ℝ j (fun x ↦ typeILongCutoff r wX X Y (x * v)) u :=
    ((typeILongCutoff_contDiff r wX X Y).comp (contDiff_id.mul contDiff_const)).contDiffAt.of_le (by simp)
  change M ^ j * |iteratedDeriv j ((typeILongCutoff r wM L R) *
    (fun x ↦ typeILongCutoff r wX X Y (x * v))) u| ≤ _
  rw [iteratedDeriv_mul hl hr]
  calc
    _ ≤ M ^ j * ∑ i ∈ range (j + 1), |(j.choose i : ℝ) *
        iteratedDeriv i (typeILongCutoff r wM L R) u *
          iteratedDeriv (j - i) (fun x ↦ typeILongCutoff r wX X Y (x * v)) u| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (M ^ i * |iteratedDeriv i (typeILongCutoff r wM L R) u|) *
        (M ^ (j - i) * |iteratedDeriv (j - i) (fun x ↦ typeILongCutoff r wX X Y (x * v)) u|) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hp : M ^ j = M ^ i * M ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
      rw [hp]
      ring
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (8 * (r + 1 : ℝ) * M / wM) ^ i * (8 * (r + 1 : ℝ) * M * |v| / wX) ^ (j - i) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      apply mul_le_mul _ (typeILongCutoff_product_derivative_bound r (j - i) (by omega) hwX hM X Y u v)
        (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ M ^ i * (8 * (r + 1 : ℝ) / wM) ^ i :=
          mul_le_mul_of_nonneg_left (typeILongCutoff_derivative_bound r i (hij.trans hj) hwM L R u) (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring
    _ = _ := by
      rw [add_pow]
      apply sum_congr rfl
      intro i hi
      ring

theorem typeILogJointCutoff_normalized_raw_bound (r K j : ℕ) (hj : j ≤ K) (hKr : K ≤ r + 1)
    {wM wX M u : ℝ} (hwM : 0 < wM) (hwX : 0 < wX) (hM : 0 < M) (hu : 0 < u) (hMu : M ≤ 2 * u)
    (L R X Y v : ℝ) :
    M ^ j * |iteratedDeriv j (fun x ↦ typeILogJointCutoff r wM wX L R X Y x v) u| ≤
      K.factorial * (1 + |Real.log u|) *
        (2 + 8 * (r + 1 : ℝ) * M / wM + 8 * (r + 1 : ℝ) * M * |v| / wX) ^ j := by
  have hl : ContDiffAt ℝ j (typeILogLongCutoff r wM L R) u :=
    (Real.contDiffAt_log.mpr hu.ne').mul ((typeILongCutoff_contDiff r wM L R).contDiffAt.of_le (by simp))
  have hr : ContDiffAt ℝ j (fun x ↦ typeILongCutoff r wX X Y (x * v)) u :=
    ((typeILongCutoff_contDiff r wX X Y).comp (contDiff_id.mul contDiff_const)).contDiffAt.of_le (by simp)
  change M ^ j * |iteratedDeriv j ((typeILogLongCutoff r wM L R) *
    (fun x ↦ typeILongCutoff r wX X Y (x * v))) u| ≤ _
  rw [iteratedDeriv_mul hl hr]
  calc
    _ ≤ M ^ j * ∑ i ∈ range (j + 1), |(j.choose i : ℝ) *
        iteratedDeriv i (typeILogLongCutoff r wM L R) u *
          iteratedDeriv (j - i) (fun x ↦ typeILongCutoff r wX X Y (x * v)) u| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (M ^ i * |iteratedDeriv i (typeILogLongCutoff r wM L R) u|) *
        (M ^ (j - i) * |iteratedDeriv (j - i) (fun x ↦ typeILongCutoff r wX X Y (x * v)) u|) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hp : M ^ j = M ^ i * M ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
      rw [hp]
      ring
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) *
        (K.factorial * (1 + |Real.log u|) * (2 + 8 * (r + 1 : ℝ) * M / wM) ^ i) *
        (8 * (r + 1 : ℝ) * M * |v| / wX) ^ (j - i) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (typeILogLongCutoff_normalized_raw_bound_order r K i (hij.trans hj) hKr hwM hM hu hMu L R) (Nat.cast_nonneg _))
        (typeILongCutoff_product_derivative_bound r (j - i) (by omega) hwX hM.le X Y u v)
        (by positivity) (by positivity)
    _ = _ := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

end

end Erdos287.PairPrimeMoment
