import Erdos287.ThresholdBounds

namespace Erdos287

attribute [local irreducible] sieveDimension M26

theorem log_two_add_le_small_rpow {v : ℝ} (hv : 1 ≤ v) :
    Real.log (2 + v) ≤ 3000000 * v ^ (1 / 1000000 : ℝ) := by
  have hvpos : 0 < v := by linarith
  have hP : 1 ≤ v ^ (1 / 1000000 : ℝ) := Real.one_le_rpow hv (by norm_num)
  have hlogv := Real.log_le_rpow_div hvpos.le (by norm_num : (0 : ℝ) < 1 / 1000000)
  have hlog3 : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 2 + v)
    (show 2 + v ≤ 3 * v by linarith)
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hvpos.ne'] at hlog
  norm_num only [div_div, div_one, one_div, inv_inv] at hlogv
  linarith

private theorem common_scale_constant_bound (k : ℕ) (hk : 26 ≤ k) :
    (3000000 : ℝ) ≤ (2 : ℝ) ^ (3 * k ^ 6) := by
  have hk6 : 8 ≤ k ^ 6 := by
    calc
      8 ≤ 2 ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 6
  calc
    (3000000 : ℝ) ≤ 2 ^ 24 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The exponent margin in the common-scale estimate. -/
theorem common_scale_exponent_budget (k : ℕ) (hk : 26 ≤ k) :
    1000000 * (k ^ 8 + 3 * k ^ 6 + 6) ≤ 999 * (1024 * k ^ 8 - 3) := by
  have hk2 : 400 ≤ k ^ 2 := by
    calc
      400 ≤ 26 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hk 2
  have hk6 : 1 ≤ k ^ 6 := Nat.succ_le_of_lt (pow_pos (show 0 < k by omega) 6)
  have hk8 : 400 * k ^ 6 ≤ k ^ 8 := by
    calc
      400 * k ^ 6 ≤ k ^ 2 * k ^ 6 := Nat.mul_le_mul_right _ hk2
      _ = k ^ 8 := by rw [← pow_add]
  have hbudget (q r : ℕ) (hqr : 400 * r ≤ q) (hr : 1 ≤ r) :
      1000000 * (q + 3 * r + 6) ≤ 999 * (1024 * q - 3) := by omega
  exact hbudget _ _ hk8 hk6

private theorem dyadic_le_rpow_of_exponent_budget {e f : ℕ} {v : ℝ}
    (he : 1000000 * e ≤ 999 * f) (hv : (2 : ℝ) ^ f ≤ v) :
    (2 : ℝ) ^ e ≤ v ^ (999 / 1000000 : ℝ) := by
  have hvpos : 0 < v := (pow_pos (by norm_num : (0 : ℝ) < 2) f).trans_le hv
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ f) hv
  rw [Real.log_pow] at hlog
  have he' : (1000000 : ℝ) * e ≤ 999 * f := by exact_mod_cast he
  have hmul := mul_le_mul_of_nonneg_right he' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply Real.le_rpow_of_log_le hvpos
  rw [Real.log_pow]
  nlinarith only [hlog, hmul]

/-- The common-scale comparison with an arbitrary sieve dimension. -/
theorem common_scale_bound_of_dyadic_lower (k : ℕ) (hk : 26 ≤ k) {v C : ℝ}
    (hv : (2 : ℝ) ^ (1024 * k ^ 8 - 3) ≤ v)
    (hC : C ≤ (2 : ℝ) ^ (3 * k ^ 6)) :
    (2 : ℝ) ^ (k ^ 8 + 4) * (C + Real.log (2 + v)) ≤ v ^ (1 / 1000 : ℝ) := by
  have hvone : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hvpos : 0 < v := by linarith
  have hP : 1 ≤ v ^ (1 / 1000000 : ℝ) := Real.one_le_rpow hvone (by norm_num)
  have hPnonneg : 0 ≤ v ^ (1 / 1000000 : ℝ) := hP.trans' (by norm_num)
  have hB := common_scale_constant_bound k hk
  have hlog := log_two_add_le_small_rpow hvone
  have hbracket : C + Real.log (2 + v) ≤
      (2 : ℝ) ^ (3 * k ^ 6 + 2) * v ^ (1 / 1000000 : ℝ) := by
    rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hlogB := (mul_le_mul_of_nonneg_right hB hPnonneg).trans' hlog
    have hCB : C ≤ (2 : ℝ) ^ (3 * k ^ 6) * v ^ (1 / 1000000 : ℝ) := by
      exact hC.trans (le_mul_of_one_le_right (by positivity) hP)
    have hprod : 0 ≤ (2 : ℝ) ^ (3 * k ^ 6) * v ^ (1 / 1000000 : ℝ) := by positivity
    nlinarith only [hlogB, hCB, hprod]
  have hdyadic := dyadic_le_rpow_of_exponent_budget (common_scale_exponent_budget k hk) hv
  calc
    (2 : ℝ) ^ (k ^ 8 + 4) * (C + Real.log (2 + v)) ≤
        (2 : ℝ) ^ (k ^ 8 + 4) *
          ((2 : ℝ) ^ (3 * k ^ 6 + 2) * v ^ (1 / 1000000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = (2 : ℝ) ^ (k ^ 8 + 3 * k ^ 6 + 6) * v ^ (1 / 1000000 : ℝ) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ v ^ (999 / 1000000 : ℝ) * v ^ (1 / 1000000 : ℝ) :=
      mul_le_mul_of_nonneg_right hdyadic hPnonneg
    _ = v ^ (1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hvpos]
      norm_num

/-- The common-scale estimate at every quarter-scale variable above `M26`. -/
theorem common_scale_bound {t C : ℝ} (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t)
    (hC : C ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6)) :
    (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (C + Real.log (2 + Real.log t)) ≤
      (Real.log t) ^ (1 / 1000 : ℝ) := by
  apply common_scale_bound_of_dyadic_lower sieveDimension sieveDimension_ge_26 _ hC
  apply two_pow_le_log_of_M26_quarter_le _ ht
  have := threshold_exponent_ge_1024
  omega

end Erdos287
