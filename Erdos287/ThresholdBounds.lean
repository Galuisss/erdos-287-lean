import Erdos287.Threshold

namespace Erdos287

attribute [local irreducible] sieveDimension M26

theorem sieveDimension_ge_26 : 26 ≤ sieveDimension := by
  have hpow : 1 ≤ (2 : ℕ) ^ 16000000 := one_le_pow₀ (by norm_num)
  unfold sieveDimension
  omega

theorem sieveDimension_pos : 0 < sieveDimension := by
  have := sieveDimension_ge_26
  omega

theorem threshold_exponent_ge_1024 : 1024 ≤ 1024 * sieveDimension ^ 8 := by
  have hpow : 1 ≤ sieveDimension ^ 8 := Nat.succ_le_of_lt (pow_pos sieveDimension_pos 8)
  omega

/-- Compare with the outer power without evaluating either tower exponent. -/
private theorem two_pow_le_thresholdForDimension (k e : ℕ)
    (he : e ≤ 2 ^ (1024 * k ^ 8)) : 2 ^ e ≤ thresholdForDimension k := by
  unfold thresholdForDimension
  exact Nat.pow_le_pow_right (n := 2) (by decide) he

theorem two_pow_le_M26 {e : ℕ} (he : e ≤ 2 ^ (1024 * sieveDimension ^ 8)) :
    2 ^ e ≤ M26 := by
  unfold M26
  exact two_pow_le_thresholdForDimension sieveDimension e he

private theorem thresholdForDimension_ge_100000 (k : ℕ) (hk : 0 < k) :
    100000 ≤ thresholdForDimension k := by
  have hpow : 1 ≤ k ^ 8 := Nat.succ_le_of_lt (pow_pos hk 8)
  have hinner : 17 ≤ 2 ^ (1024 * k ^ 8) := by
    calc
      17 ≤ 2 ^ 5 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  exact (show 100000 ≤ 2 ^ 17 by norm_num).trans
    (two_pow_le_thresholdForDimension k 17 hinner)

theorem M26_ge_100000 : 100000 ≤ M26 := by
  unfold M26
  exact thresholdForDimension_ge_100000 sieveDimension sieveDimension_pos

theorem M26_pos : 0 < M26 := by
  have := M26_ge_100000
  omega

theorem one_lt_M26 : 1 < M26 := by
  have := M26_ge_100000
  omega

theorem M26_cast_pos : (0 : ℝ) < M26 := by exact_mod_cast M26_pos

/-- The exact logarithm of the symbolic threshold. -/
private theorem log_thresholdForDimension (k : ℕ) :
    Real.log (thresholdForDimension k : ℝ) = (2 : ℝ) ^ (1024 * k ^ 8) * Real.log 2 := by
  unfold thresholdForDimension
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem log_M26 : Real.log (M26 : ℝ) =
    (2 : ℝ) ^ (1024 * sieveDimension ^ 8) * Real.log 2 := by
  unfold M26
  exact log_thresholdForDimension sieveDimension

theorem pos_of_M26_quarter_le {t : ℝ} (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    0 < t :=
  (Real.rpow_pos_of_pos M26_cast_pos _).trans_le ht

/-- All quarter-scale variables inherit the full symbolic logarithmic lower bound. -/
theorem log_lower_bound_of_M26_quarter_le {t : ℝ}
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (1024 * sieveDimension ^ 8) * Real.log 2 / 4 ≤ Real.log t := by
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos M26_cast_pos _) ht
  rw [Real.log_rpow M26_cast_pos, log_M26] at hlog
  linarith

/-- Three powers of two pay for the quarter scale and the factor `log 2`. -/
theorem two_pow_le_log_of_M26_quarter_le {e : ℕ} {t : ℝ}
    (he : e + 3 ≤ 1024 * sieveDimension ^ 8)
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ e ≤ Real.log t := by
  have hlog := log_lower_bound_of_M26_quarter_le ht
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (1024 * sieveDimension ^ 8) := by positivity
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogsmall : (2 : ℝ) ^ (1024 * sieveDimension ^ 8) / 8 ≤ Real.log t := by
    have hprod := mul_nonneg hpow (sub_nonneg.mpr hlogtwo)
    generalize (2 : ℝ) ^ (1024 * sieveDimension ^ 8) = P at hlog hprod ⊢
    nlinarith only [hlog, hprod]
  have hepow : (2 : ℝ) ^ (e + 3) ≤ (2 : ℝ) ^ (1024 * sieveDimension ^ 8) :=
    pow_le_pow_right₀ (by norm_num) he
  rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num] at hepow
  linarith

theorem one_le_log_of_M26_quarter_le {t : ℝ}
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) : 1 ≤ Real.log t := by
  have h := two_pow_le_log_of_M26_quarter_le (e := 0)
    (by have := threshold_exponent_ge_1024; omega) ht
  simpa only [pow_zero] using h

theorem log_log_lower_bound_of_M26_quarter_le {e : ℕ} {t : ℝ}
    (he : e + 3 ≤ 1024 * sieveDimension ^ 8)
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (e : ℝ) * Real.log 2 ≤ Real.log (Real.log t) := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ e)
    (two_pow_le_log_of_M26_quarter_le he ht)
  simpa only [Real.log_pow] using h

private theorem le_rpow_one_div_thousand {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : a ^ 1000 ≤ v) : a ≤ v ^ (1 / 1000 : ℝ) := by
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos ha hv (by norm_num : (0 : ℝ) < 1000)).mpr
  rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h

/-- A dyadic exponent budget for the common `v^(1/1000)` error allowance. -/
theorem two_pow_le_log_rpow_of_M26_quarter_le {e : ℕ} {t : ℝ}
    (he : 1000 * e + 3 ≤ 1024 * sieveDimension ^ 8)
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ e ≤ (Real.log t) ^ (1 / 1000 : ℝ) := by
  apply le_rpow_one_div_thousand (by positivity)
    (le_trans (by norm_num) (one_le_log_of_M26_quarter_le ht))
  rw [← pow_mul]
  simpa only [Nat.mul_comm] using two_pow_le_log_of_M26_quarter_le he ht

theorem obstruction_power_le_log_of_M26_quarter_le {t : ℝ}
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (4 * sieveDimension ^ 8) ≤ Real.log t := by
  apply two_pow_le_log_of_M26_quarter_le _ ht
  have hpow : 1 ≤ sieveDimension ^ 8 := Nat.succ_le_of_lt (pow_pos sieveDimension_pos 8)
  omega

theorem sieve_coefficient_le_log_rpow_of_M26_quarter_le {t : ℝ}
    (ht : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ t) :
    (2 : ℝ) ^ (sieveDimension ^ 8 + 4) ≤ (Real.log t) ^ (1 / 1000 : ℝ) := by
  apply two_pow_le_log_rpow_of_M26_quarter_le _ ht
  have hpow : 256 ≤ sieveDimension ^ 8 := by
    calc
      256 = 2 ^ 8 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by have := sieveDimension_ge_26; omega) 8
  have hbudget (q : ℕ) (hq : 256 ≤ q) : 1000 * (q + 4) + 3 ≤ 1024 * q := by omega
  exact hbudget _ hpow

end Erdos287
