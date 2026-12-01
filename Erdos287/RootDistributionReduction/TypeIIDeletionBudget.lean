import Erdos287.RootDistributionReduction.Endpoints

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

/-- The explicit polylogarithmic loss covers the complete Fourier-family
variation and the fixed number of HB/product-box indices. -/
theorem deletion_polylog_budget {v : ℝ} (hv : (2 : ℝ) ^ (4096 : ℕ) ≤ v) {J : ℕ} (hJ : J ≤ 10 ^ 20) :
    (100 * v) ^ J * Real.exp (-(v ^ (1 / 16 : ℝ)) / 8) ≤
      Real.exp (-(v ^ (1 / 16 : ℝ)) / 16) := by
  have hv1 : 1 ≤ v := (show (1 : ℝ) ≤ 2 ^ (4096 : ℕ) from one_le_pow₀ (by norm_num)).trans hv
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  let w := v ^ (1 / 32 : ℝ)
  have hw : (10 : ℝ) ^ 30 ≤ w := by
    have heq : ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) = (2 : ℝ) ^ (128 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (128 : ℕ) := by norm_num
      _ = ((2 : ℝ) ^ (4096 : ℕ)) ^ (1 / 32 : ℝ) := heq.symm
      _ ≤ w := Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hw0 : 0 ≤ w := Real.rpow_nonneg hv0.le _
  have hwsq : w ^ 2 = v ^ (1 / 16 : ℝ) := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast hv0.le]
    norm_num
  have hlogv : Real.log v ≤ 32 * w := by
    have hh := Real.log_le_rpow_div hv0.le (by norm_num : (0 : ℝ) < 1 / 32)
    dsimp [w]
    norm_num at hh ⊢
    linarith only [hh]
  have hlog100 : Real.log (100 : ℝ) ≤ 99 := by
    simpa only [show (100 : ℝ) - 1 = 99 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
  have hJr : (J : ℝ) ≤ (10 : ℝ) ^ 20 := by exact_mod_cast hJ
  have hlogbase0 : 0 ≤ Real.log (100 * v) := Real.log_nonneg (by nlinarith only [hv1])
  have hlogbase : Real.log (100 * v) ≤ 99 + 32 * w := by
    rw [Real.log_mul (by norm_num : (100 : ℝ) ≠ 0) hv0.ne']
    linarith only [hlog100, hlogv]
  have hmul := mul_le_mul hJr hlogbase hlogbase0 (by positivity : (0 : ℝ) ≤ 10 ^ 20)
  have hquadratic := mul_nonneg (sub_nonneg.mpr hw) hw0
  have hbudget : (J : ℝ) * Real.log (100 * v) ≤ v ^ (1 / 16 : ℝ) / 16 := by
    rw [← hwsq]
    norm_num at hmul hquadratic hw ⊢
    nlinarith only [hmul, hquadratic, hw]
  rw [← Real.exp_log (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 100) hv0) J), ← Real.exp_add, Real.log_pow]
  apply Real.exp_le_exp.mpr
  linarith only [hbudget]

attribute [local irreducible] sieveDimension M26

theorem deletion_log_scale_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (2 : ℝ) ^ (4096 : ℕ) ≤ Real.log N := by
  have hk2 : 2 ≤ sieveDimension := by have := sieveDimension_ge_26; omega
  have hpow : (2 : ℕ) ^ 8 ≤ sieveDimension ^ 8 := Nat.pow_le_pow_left hk2 8
  apply two_pow_le_log_of_M26_quarter_le _ hN
  norm_num at hpow ⊢
  omega

theorem deletion_polylog_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {J : ℕ} (hJ : J ≤ 10 ^ 20) :
    (100 * Real.log N) ^ J * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) ≤
      Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 16) :=
  deletion_polylog_budget (deletion_log_scale_M26 hN) hJ

theorem hb_log_box_factor_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {B T : ℕ}
    (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T) :
    1 + Real.log (2 * (B : ℝ)) ≤ 4 * Real.log N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  have hBb : (B : ℝ) ≤ N ^ (1001 / 1000 : ℝ) :=
    (by exact_mod_cast hBT : (B : ℝ) ≤ A.primeForm i T).trans
      ((primeForm_endpoint_bounds_M26 A hD hN i hTN).trans
        (Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le (by norm_num)))
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hh := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hB0)
    (mul_le_mul_of_nonneg_left hBb (by norm_num : (0 : ℝ) ≤ 2))
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hN0 _).ne', Real.log_rpow hN0] at hh
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith only [hh, hlog2, hv]

theorem deletion_box_family_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) {B T J : ℕ}
    (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T) (hJ : J + 32 ≤ 10 ^ 20) :
    (100 * Real.log N) ^ J * (1 + Real.log (2 * (B : ℝ))) ^ 32 *
      Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) ≤
        Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 16) := by
  have hv := one_le_log_of_M26_quarter_le hN
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hbase0 : 0 ≤ 1 + Real.log (2 * (B : ℝ)) := by
    have hh := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (B : ℝ) by linarith only [hB1])
    linarith only [hh]
  have hlogbound := hb_log_box_factor_M26 A hD hN i hB hTN hBT
  have hbase : 1 + Real.log (2 * (B : ℝ)) ≤ 100 * Real.log N := by linarith only [hlogbound, hv]
  have hpow := pow_le_pow_left₀ hbase0 hbase 32
  calc
    _ ≤ ((100 * Real.log N) ^ J * (100 * Real.log N) ^ 32) *
        Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by gcongr
    _ = (100 * Real.log N) ^ (J + 32) * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by rw [pow_add]
    _ ≤ _ := deletion_polylog_budget_M26 hN hJ

end

end Erdos287.PairPrimeMoment
