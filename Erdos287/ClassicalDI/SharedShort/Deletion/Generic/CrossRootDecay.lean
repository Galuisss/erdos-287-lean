import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossRootBudget

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem Region.crossRootTail_weight_bound {ι : Type*} (R : Region ι) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w)
    (hgeom : 64 * R.S * R.V ≤ R.M) :
    (∑ z ∈ R.crossRootTail w, R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let v := Real.log R.x
  let K : ℝ := R.factors.card + 1
  have hv : (10 : ℝ) ^ 24 ≤ v := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      log_ge_one_e24_of_quarter R.common_start
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hr : 1 ≤ v ^ (1 / 4 : ℝ) := Real.one_le_rpow hv1 (by norm_num)
  have hexp2 : 2 ≤ Real.exp (v ^ (1 / 4 : ℝ)) := by
    have hh := Real.add_one_le_exp (v ^ (1 / 4 : ℝ))
    linarith only [hr, hh]
  have hw1 : 1 < w := by linarith only [hw, hexp2]
  have hinv : 1 / (w - 1) ≤ 2 * Real.exp (-(v ^ (1 / 4 : ℝ))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith only [hw1] : 0 < w - 1) (Real.exp_pos _)).mpr
    linarith only [hw, hexp2]
  have hR := R.volume_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hW : 0 ≤ ∑ z ∈ R.crossRootTail w, R.indexWeight z :=
    Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  have hsq : (∑ z ∈ R.crossRootTail w, R.indexWeight z) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ ((R.crossRootTail w).card : ℝ) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        R.weighted_subset_sq _ (Finset.filter_subset _ _)
      _ ≤ (10000 * K * R.volume / (w - 1)) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (R.crossRootTail_card hw1 hgeom) hR) (Real.exp_nonneg _)
      _ ≤ (10000 * K * R.volume * (2 * Real.exp (-(v ^ (1 / 4 : ℝ))))) *
          R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_right _ hR
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (mul_nonneg (by norm_num) hK) hR)
      _ = K * (R.volume ^ 2 * (20000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)))) := by
        simp only [Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ Real.exp (v ^ (1 / 1000 : ℝ)) *
          (R.volume ^ 2 * (20000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)))) :=
        mul_le_mul_of_nonneg_right R.factor_count_exp_bound (by positivity)
      _ = R.volume ^ 2 * (20000 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))) := by
        rw [show 2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ) =
          v ^ (1 / 1000 : ℝ) + (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) by ring,
          Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rough_two_error_budget hv) (sq_nonneg _)
  have he : (R.volume * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← he] at hsq
  exact (sq_le_sq₀ hW (mul_nonneg hR (Real.exp_nonneg _))).mp hsq

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
