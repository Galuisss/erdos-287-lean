import Erdos287.CommonScale

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem source_divisor_prefactor_M26 {N C : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hC : 0 < C)
    (hlogC : Real.log C ≤ (2 : ℝ) ^ (sieveDimension ^ 8))
    (R K : ℕ) (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hK : K ≤ 2 ^ (sieveDimension ^ 8)) :
    C * (1 + Real.log R) ^ K ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  have hL : 0 < 1 + Real.log R := by linarith [Real.log_natCast_nonneg R]
  have hlogL : 0 ≤ Real.log (1 + Real.log R) := Real.log_nonneg (by linarith [Real.log_natCast_nonneg R])
  have hlogR : Real.log R ≤ 3 * Real.log N := by
    by_cases hR0 : R = 0
    · simpa only [hR0, Nat.cast_zero, Real.log_zero] using (by linarith : 0 ≤ 3 * Real.log N)
    · have hRp : 0 < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hR0
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hRp hR
  have hlog2 : 0 ≤ Real.log (2 + Real.log N) := Real.log_nonneg (by linarith)
  have hlogcmp : Real.log (1 + Real.log R) ≤ 3 + Real.log (2 + Real.log N) := by
    calc
      _ ≤ Real.log (4 * (2 + Real.log N)) := Real.log_le_log hL (by linarith)
      _ = Real.log 4 + Real.log (2 + Real.log N) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hK' : (K : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 8) := by exact_mod_cast hK
  have hscale := common_scale_bound (C := 1) hN
    (show (1 : ℝ) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) from one_le_pow₀ (by norm_num))
  have hlog : Real.log (C * (1 + Real.log R) ^ K) ≤ (Real.log N) ^ (1 / 1000 : ℝ) := by
    rw [Real.log_mul hC.ne' (pow_pos hL _).ne', Real.log_pow]
    apply le_trans _ hscale
    have hterm := mul_le_mul hK' hlogcmp hlogL (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 8))
    have hpow : (2 : ℝ) ^ (sieveDimension ^ 8 + 4) = 16 * (2 : ℝ) ^ (sieveDimension ^ 8) := by
      rw [pow_add, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num, mul_comm]
    rw [hpow]
    nlinarith only [hlogC, hterm, hlog2,
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sieveDimension ^ 8)]
  calc
    _ = Real.exp (Real.log (C * (1 + Real.log R) ^ K)) := (Real.exp_log (mul_pos hC (pow_pos hL _))).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem source_divisor_polylog_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (R K : ℕ)
    (hR : (R : ℝ) ≤ N ^ (3 : ℕ)) (hK : K ≤ 2 ^ (sieveDimension ^ 8)) :
    (1 + Real.log R) ^ K ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have h := source_divisor_prefactor_M26 (C := 1) hN (by norm_num)
    (by rw [Real.log_one]; exact pow_nonneg (by norm_num) _) R K hR hK
  simpa only [one_mul] using h

end

end Erdos287.PairPrimeMoment
