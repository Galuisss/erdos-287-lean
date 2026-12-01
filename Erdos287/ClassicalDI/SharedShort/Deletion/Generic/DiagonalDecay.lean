import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.Diagonal

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

theorem diagonal_exponential_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    160000 * Real.exp (v ^ (1 / 1000 : ℝ) - b5Tau * v) ≤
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
  have hlog : Real.log (160000 : ℝ) ≤ 159999 := by
    simpa only [show (160000 : ℝ) - 1 = 159999 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 160000)
  have hmain : 50 * Real.sqrt v ≤ b5Tau * v := by
    have hh := mul_nonneg (by norm_num [b5Tau] : (0 : ℝ) ≤ b5Tau)
      (mul_nonneg (by linarith only [hs] : 0 ≤ Real.sqrt v - 1000000000000)
        (Real.sqrt_nonneg v))
    rw [sub_mul, Real.mul_self_sqrt hv0] at hh
    norm_num [b5Tau] at hh ⊢
    linarith only [hh]
  calc
    _ = Real.exp (Real.log 160000 + (v ^ (1 / 1000 : ℝ) - b5Tau * v)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 160000)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hs, hp₁, hp₂, hlog, hmain])

theorem Region.diagonal_density {ι : Type*} (R : Region ι) :
    10000 * R.M * R.V ≤
      160000 * R.volume * Real.exp (-b5Tau * Real.log R.x) := by
  have hxpos := pos_of_M26_quarter_le R.common_start
  have hp : 0 < R.x ^ b5Tau := Real.rpow_pos_of_pos hxpos _
  have hd : R.x ^ b5Tau * R.S ≤ 16 * R.V := by
    have hh := (le_div_iff₀ R.S_pos).mp R.scale_separation
    linarith only [hh]
  have hprod := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 10000 * R.M * R.V by positivity [R.M_nonneg, R.V_nonneg])
  have hh : (10000 * R.M * R.V) * R.x ^ b5Tau ≤ 160000 * R.volume := by
    unfold Region.volume
    rw [← mul_div_assoc]
    apply (le_div_iff₀ R.S_pos).mpr
    nlinarith only [hprod]
  have he : Real.exp (-b5Tau * Real.log R.x) = (R.x ^ b5Tau)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
    congr 1
    ring
  rw [he, ← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr hh

theorem Region.diagonal_weight_bound {ι : Type*} (R : Region ι) :
    (∑ z ∈ R.diagonal, R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have hW : 0 ≤ ∑ z ∈ R.diagonal, R.indexWeight z :=
    Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  have hR := R.volume_nonneg
  have hv : (10 : ℝ) ^ 24 ≤ Real.log R.x := by
    simpa only [show (10 : ℝ) ^ 24 = 1000000000000000000000000 by norm_num] using
      log_ge_one_e24_of_quarter R.common_start
  have hbudget := diagonal_exponential_budget hv
  have hsq : (∑ z ∈ R.diagonal, R.indexWeight z) ^ 2 ≤
      R.volume ^ 2 * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 4) := by
    calc
      _ ≤ 10000 * R.M * R.V * R.volume *
          Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) := R.diagonal_weight_sq
      _ ≤ (160000 * R.volume * Real.exp (-b5Tau * Real.log R.x)) * R.volume *
          Real.exp ((Real.log R.x) ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right R.diagonal_density hR)
          (Real.exp_nonneg _)
      _ = R.volume ^ 2 * (160000 * Real.exp
          ((Real.log R.x) ^ (1 / 1000 : ℝ) - b5Tau * Real.log R.x)) := by
        simp only [neg_mul, Real.exp_sub, Real.exp_neg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
  have he : (R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8)) ^ 2 =
      R.volume ^ 2 * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [← he] at hsq
  exact (sq_le_sq₀ hW (mul_nonneg hR (Real.exp_nonneg _))).mp hsq

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
