import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped ContDiff

theorem averagedCutoff_affine_derivative_bound (r j : ℕ) (hj : j ≤ r + 1) (a b u : ℝ) :
    |iteratedDeriv j (fun x ↦ KernelIntegrals.averagedCutoff r (a * x + b)) u| ≤
      (|a| * (4 * (r + 1 : ℝ))) ^ j := by
  have hc : ContDiff ℝ j (fun x ↦ KernelIntegrals.averagedCutoff r (x + b)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have he : (fun x ↦ KernelIntegrals.averagedCutoff r (a * x + b)) =
      (fun x ↦ (fun y ↦ KernelIntegrals.averagedCutoff r (y + b)) (a * x)) := rfl
  rw [he, iteratedDeriv_comp_const_mul hc]
  simp only [iteratedDeriv_comp_add_const, abs_mul, abs_pow]
  calc
    _ ≤ |a| ^ j * (4 * (r : ℝ) + 4) ^ j := mul_le_mul_of_nonneg_left
      (KernelIntegrals.averagedCutoff_derivative_bound r j hj _) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem typeILongCutoff_left_derivative_bound (r j : ℕ) (hj : j ≤ r + 1)
    {w : ℝ} (hw : 0 < w) (L u : ℝ) :
    |iteratedDeriv j (fun x ↦ KernelIntegrals.averagedCutoff r ((L + w - x) / w)) u| ≤
      (4 * (r + 1 : ℝ) / w) ^ j := by
  have he : (fun x ↦ KernelIntegrals.averagedCutoff r ((L + w - x) / w)) =
      (fun x ↦ KernelIntegrals.averagedCutoff r ((-w⁻¹) * x + (L + w) / w)) := by
    funext x
    congr 1
    ring
  rw [he]
  apply (averagedCutoff_affine_derivative_bound r j hj (-w⁻¹) ((L + w) / w) u).trans_eq
  congr 1
  rw [abs_neg, abs_inv, abs_of_pos hw]
  ring

theorem typeILongCutoff_right_derivative_bound (r j : ℕ) (hj : j ≤ r + 1)
    {w : ℝ} (hw : 0 < w) (R u : ℝ) :
    |iteratedDeriv j (fun x ↦ KernelIntegrals.averagedCutoff r ((x - (R - w)) / w)) u| ≤
      (4 * (r + 1 : ℝ) / w) ^ j := by
  have he : (fun x ↦ KernelIntegrals.averagedCutoff r ((x - (R - w)) / w)) =
      (fun x ↦ KernelIntegrals.averagedCutoff r (w⁻¹ * x - (R - w) / w)) := by
    funext x
    congr 1
    ring
  rw [he]
  apply (averagedCutoff_affine_derivative_bound r j hj w⁻¹ (-((R - w) / w)) u).trans_eq
  congr 1
  rw [abs_inv, abs_of_pos hw]
  ring

theorem typeILongCutoff_derivative_bound (r j : ℕ) (hj : j ≤ r + 1)
    {w : ℝ} (hw : 0 < w) (L R u : ℝ) :
    |iteratedDeriv j (typeILongCutoff r w L R) u| ≤ (8 * (r + 1 : ℝ) / w) ^ j := by
  have hl : ContDiff ℝ j (fun x ↦ KernelIntegrals.averagedCutoff r ((L + w - x) / w)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      ((contDiff_const.sub contDiff_id).div_const w)).of_le (by simp)
  have hr : ContDiff ℝ j (fun x ↦ KernelIntegrals.averagedCutoff r ((x - (R - w)) / w)) :=
    ((KernelIntegrals.averagedCutoff_contDiff r).comp
      ((contDiff_id.sub contDiff_const).div_const w)).of_le (by simp)
  change |iteratedDeriv j ((fun x ↦ KernelIntegrals.averagedCutoff r ((L + w - x) / w)) *
    (fun x ↦ KernelIntegrals.averagedCutoff r ((x - (R - w)) / w))) u| ≤ _
  rw [iteratedDeriv_mul hl.contDiffAt hr.contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) *
        iteratedDeriv i (fun x ↦ KernelIntegrals.averagedCutoff r ((L + w - x) / w)) u *
        iteratedDeriv (j - i) (fun x ↦ KernelIntegrals.averagedCutoff r ((x - (R - w)) / w)) u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (4 * (r + 1 : ℝ) / w) ^ i * (4 * (r + 1 : ℝ) / w) ^ (j - i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (typeILongCutoff_left_derivative_bound r i (hij.trans hj) hw L u)
          (Nat.cast_nonneg _))
        (typeILongCutoff_right_derivative_bound r (j - i) (by omega) hw R u)
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show 8 * (r + 1 : ℝ) / w = 4 * (r + 1 : ℝ) / w + 4 * (r + 1 : ℝ) / w by ring, add_pow]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end

end Erdos287.PairPrimeMoment
