import Erdos287.TypeIIDeletions.QuotientOverlapTail

namespace Erdos287.TypeIIDeletions

open Erdos287.AffineDivisorMean

theorem small_error_le_overlap_eighth {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    8 * v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 16 : ℝ) := by
  have hv0 : 0 < v := by linarith only [hv]
  have hd : (2 : ℝ) ^ 72 ≤ v := (by norm_num : (2 : ℝ) ^ 72 ≤ 10 ^ 24).trans hv
  have hr : (8 : ℝ) ≤ v ^ (1 / 16 - 1 / 1000 : ℝ) := by
    calc
      _ = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (72 * (1 / 16 - 1 / 1000 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ 72) ^ (1 / 16 - 1 / 1000 : ℝ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 72 (1 / 16 - 1 / 1000 : ℝ)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hd (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hv0.le (1 / 1000 : ℝ))
  rw [← Real.rpow_add hv0] at hh
  norm_num at hh
  exact hh

theorem overlap_two_error_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    20000 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ)) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 4) := by
  have hsmall := small_error_le_overlap_eighth hv
  have hb : (30 : ℝ) ≤ v ^ (1 / 16 : ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 30 ^ 16)
      ((by norm_num : (30 : ℝ) ^ 16 ≤ 10 ^ 24).trans hv) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 30)] at hh
    norm_num at hh
    exact hh
  have hlog : Real.log (20000 : ℝ) ≤ 15 := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 20000) (by norm_num : (20000 : ℝ) ≤ 2 ^ 15)
    rw [Real.log_pow] at hh
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh, ht]
  calc
    _ = Real.exp (Real.log 20000 + (2 * v ^ (1 / 1000 : ℝ) - v ^ (1 / 16 : ℝ))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 20000)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hsmall, hb, hlog])

theorem density_two_error_budget {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    320000 * Real.exp (2 * v ^ (1 / 1000 : ℝ) - b5Tau * v) ≤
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
  have hlog : Real.log (320000 : ℝ) ≤ 319999 := by
    simpa only [show (320000 : ℝ) - 1 = 319999 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 320000)
  have hmain : 50 * Real.sqrt v ≤ b5Tau * v := by
    have hh := mul_nonneg (by norm_num [b5Tau] : (0 : ℝ) ≤ b5Tau)
      (mul_nonneg (by linarith only [hs] : 0 ≤ Real.sqrt v - 1000000000000) (Real.sqrt_nonneg v))
    rw [sub_mul, Real.mul_self_sqrt hv0] at hh
    norm_num [b5Tau] at hh ⊢
    linarith only [hh]
  calc
    _ = Real.exp (Real.log 320000 + (2 * v ^ (1 / 1000 : ℝ) - b5Tau * v)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 320000)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hs, hp₁, hp₂, hlog, hmain])

end Erdos287.TypeIIDeletions
