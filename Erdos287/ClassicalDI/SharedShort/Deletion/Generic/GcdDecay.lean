import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.DiagonalDecay
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LargeGcd

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem density_exponential_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    320000 * (2 + v) ^ 2 * Real.exp (v ^ (1 / 1000 : ℝ) - b5Tau * v) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have hs : (1000000000000 : ℝ) ≤ Real.sqrt v :=
    (Real.le_sqrt (by norm_num) hv0).mpr (by norm_num at hv ⊢; exact hv)
  have hp₁ : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hp₂ : v ^ (1 / 16 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hlogL : Real.log (2 + v) ≤ 4 * Real.sqrt v := by
    have hh := Real.log_le_rpow_div (show 0 ≤ 2 + v by linarith only [hv0])
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hh
    have hsr : Real.sqrt (2 + v) ≤ 2 * Real.sqrt v := by
      have ht := Real.sqrt_le_sqrt (show 2 + v ≤ 4 * v by linarith only [hv1])
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at ht
      norm_num at ht
      exact ht
    linarith only [hh, hsr]
  have hlog : Real.log (320000 : ℝ) ≤ 319999 := by
    simpa only [show (320000 : ℝ) - 1 = 319999 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 320000)
  have hmain : 50 * Real.sqrt v ≤ b5Tau * v := by
    have hh := mul_nonneg (by norm_num [b5Tau] : (0 : ℝ) ≤ b5Tau)
      (mul_nonneg (by linarith only [hs] : 0 ≤ Real.sqrt v - 1000000000000)
        (Real.sqrt_nonneg v))
    rw [sub_mul, Real.mul_self_sqrt hv0] at hh
    norm_num [b5Tau] at hh ⊢
    linarith only [hh]
  calc
    _ = Real.exp (Real.log 320000 + 2 * Real.log (2 + v) +
          (v ^ (1 / 1000 : ℝ) - b5Tau * v)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 320000),
        show 2 * Real.log (2 + v) = Real.log (2 + v) + Real.log (2 + v) by ring,
        Real.exp_add, Real.exp_log (by linarith only [hv0] : 0 < 2 + v)]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hs, hp₁, hp₂, hlogL, hlog, hmain])

theorem rough_exponential_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    40000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have ha : (1000 : ℝ) ≤ v ^ (1 / 8 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 10 ^ 24) hv
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have he : ((10 : ℝ) ^ 24) ^ (1 / 8 : ℝ) = 1000 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    simpa only [he] using hh
  have hp₁ : v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hp₂ : v ^ (1 / 16 : ℝ) ≤ v ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have he : (v ^ (1 / 8 : ℝ)) ^ 2 = v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast hv0]
    congr 1
    norm_num
  have hlog : Real.log (40000 : ℝ) ≤ 39999 := by
    simpa only [show (40000 : ℝ) - 1 = 39999 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 40000)
  calc
    _ = Real.exp (Real.log 40000 + (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 40000)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [ha, hp₁, hp₂, he, hlog])

theorem Region.largeGcd_weight_bound {ι : Type*} (R : Region ι) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.largeGcd w, R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let v := Real.log R.x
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
  have hW : 0 ≤ ∑ z ∈ R.largeGcd w, R.indexWeight z :=
    Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  have hcount : (R.largeGcd w).card ≤
      R.volume * (20000 * Real.exp (-(v ^ (1 / 4 : ℝ))) +
        160000 * (2 + v) ^ 2 * Real.exp (-b5Tau * v)) := by
    calc
      _ ≤ 10000 * (R.volume / (w - 1) + R.M * R.V * (2 + v) ^ 2) := R.largeGcd_card hw1
      _ ≤ 10000 * (R.volume * (2 * Real.exp (-(v ^ (1 / 4 : ℝ)))) +
          (16 * R.volume * Real.exp (-b5Tau * v)) * (2 + v) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv hR
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hd := R.diagonal_density
          linarith only [hd]
      _ = _ := by ring
  have hb₁ := rough_exponential_budget hv
  have hb₂ := density_exponential_budget hv
  have hsq : (∑ z ∈ R.largeGcd w, R.indexWeight z) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ ((R.largeGcd w).card : ℝ) * R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        R.weighted_subset_sq _ (Finset.filter_subset _ _)
      _ ≤ (R.volume * (20000 * Real.exp (-(v ^ (1 / 4 : ℝ))) +
          160000 * (2 + v) ^ 2 * Real.exp (-b5Tau * v))) *
          R.volume * Real.exp (v ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hR) (Real.exp_nonneg _)
      _ = R.volume ^ 2 * ((40000 * Real.exp (v ^ (1 / 1000 : ℝ) - v ^ (1 / 4 : ℝ)) +
          320000 * (2 + v) ^ 2 * Real.exp (v ^ (1 / 1000 : ℝ) - b5Tau * v)) / 2) := by
        simp only [neg_mul, Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hb₁, hb₂]) (sq_nonneg _)
  have he : (R.volume * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← he] at hsq
  exact (sq_le_sq₀ hW (mul_nonneg hR (Real.exp_nonneg _))).mp hsq

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
