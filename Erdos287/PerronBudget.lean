import Erdos287.Threshold

/-! Explicit numerical budgets for the 400-fold smoothing in the Möbius estimate. -/

namespace Erdos287

theorem mobius_left_line_budget {T : ℝ} (hT : Real.exp 1000000 ≤ T) :
    (10 : ℝ) ^ 1200 * T ^ (15 / 16 + 400 / 100000 + 140 / 1000000 : ℝ) ≤
      T ^ (99 / 100 : ℝ) := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hlog : (1000000 : ℝ) ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlog10 : Real.log 10 ≤ 9 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  apply Real.le_rpow_of_log_le hTpos
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hTpos _).ne',
    Real.log_pow, Real.log_rpow hTpos]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hlog, hlog10]

theorem mobius_smoothing_width_le {T : ℝ} (hT : Real.exp 1000000 ≤ T) :
    T ^ (-(1 / 100000 : ℝ)) ≤ 1 / 400 := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hlog : (1000000 : ℝ) ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he10 : (400 : ℝ) ≤ Real.exp 10 := by
    calc
      (400 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he1 _
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  calc
    T ^ (-(1 / 100000 : ℝ)) = Real.exp (Real.log T * (-(1 / 100000 : ℝ))) :=
      Real.rpow_def_of_pos hTpos _
    _ ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 400 := by
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 400) he10

theorem mobius_smoothing_endpoint_budget {T : ℝ} (hT : Real.exp 1000000 ≤ T) :
    T * (Real.exp (400 * T ^ (-(1 / 100000 : ℝ))) - 1) + 1 ≤
      1000 * T ^ (1 - 1 / 100000 : ℝ) := by
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hT
  have hTone : 1 ≤ T := by
    apply le_trans _ hT
    exact Real.one_le_exp (by norm_num)
  have hhpos : 0 < T ^ (-(1 / 100000 : ℝ)) := Real.rpow_pos_of_pos hTpos _
  have hh := mobius_smoothing_width_le hT
  have hsmall : |400 * T ^ (-(1 / 100000 : ℝ))| ≤ 1 := by
    rw [abs_of_pos (mul_pos (by norm_num) hhpos)]
    linarith
  have he := (le_abs_self (Real.exp (400 * T ^ (-(1 / 100000 : ℝ))) - 1)).trans
    (Real.abs_exp_sub_one_le hsmall)
  rw [abs_of_pos (mul_pos (by norm_num) hhpos)] at he
  have hmul : T * T ^ (-(1 / 100000 : ℝ)) = T ^ (1 - 1 / 100000 : ℝ) := by
    calc
      T * T ^ (-(1 / 100000 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(1 / 100000 : ℝ)) := by
        rw [Real.rpow_one]
      _ = T ^ (1 - 1 / 100000 : ℝ) := by
        simpa only [sub_eq_add_neg] using
          (Real.rpow_add hTpos (1 : ℝ) (-(1 / 100000 : ℝ))).symm
  have hone : 1 ≤ T ^ (1 - 1 / 100000 : ℝ) :=
    Real.one_le_rpow hTone (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left he hTpos.le]

theorem mobius_combined_error_budget {T : ℝ} (hT : Real.exp 1000000 ≤ T) :
    T ^ (99 / 100 : ℝ) + 1000 * T ^ (1 - 1 / 100000 : ℝ) ≤
      2000 * T ^ (1 - 1 / 100000 : ℝ) := by
  have hTone : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1000000)).trans hT
  have hpow := Real.rpow_le_rpow_of_exponent_le hTone
    (by norm_num : (99 / 100 : ℝ) ≤ 1 - 1 / 100000)
  have hnonneg := Real.rpow_nonneg (zero_le_one.trans hTone) (1 - 1 / 100000 : ℝ)
  linarith

end Erdos287
