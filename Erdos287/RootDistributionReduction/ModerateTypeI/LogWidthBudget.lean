import Erdos287.RootDistributionReduction.ModerateTypeI.LongLogDerivatives

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILogLongCutoff_derivative_constant_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ((30).factorial : ℝ) * (2 + 8 * (DICutoff.order + 1 : ℝ)) ^ 30 ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hc : ((30).factorial : ℝ) * (2 + 8 * (DICutoff.order + 1 : ℝ)) ^ 30 ≤ (10 : ℝ) ^ 700 := by
    calc
      _ ≤ (10 : ℝ) ^ 40 * ((10 : ℝ) ^ 22) ^ 30 := by
        gcongr
        · norm_num
        · norm_num [DICutoff.order]
      _ = _ := by rw [← pow_mul, ← pow_add]
  apply hc.trans
  apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hN)
  rw [Real.log_pow]
  have hv := log_scale_lower_M26 hN
  have hl := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hv, hl]

theorem typeILogLongCutoff_normalized_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M : ℕ) (hM : 0 < M)
    (j : ℕ) (hj : j ≤ 30) (L R u : ℝ) (hu : 1 ≤ u) (huN : u ≤ N ^ (3 : ℕ))
    (hMu : (M : ℝ) ≤ 2 * u) :
    (M : ℝ) ^ j * |iteratedDeriv j (typeILogLongCutoff DICutoff.order (typeILongWidth N M) L R) u| ≤
      N ^ ((30 : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hw := typeILongWidth_pos hN0 hM
  have hu0 : 0 < u := by linarith
  have hlog : 1 + |Real.log u| ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    rw [abs_of_nonneg (Real.log_nonneg hu)]
    have hl := Real.log_le_log hu0 huN
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [hl, one_le_log_of_M26_quarter_le hN]
  have hscale : (2 : ℝ) + 8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M ≤
      (2 + 8 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by
    have hone : 1 ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
    have he : (8 * (DICutoff.order + 1 : ℝ)) * M / typeILongWidth N M =
        (8 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by
      rw [typeILongWidth, Real.rpow_neg hN0.le]
      field_simp
    rw [he]
    nlinarith only [hone]
  have hconst : ((30).factorial : ℝ) * (2 + 8 * (DICutoff.order + 1 : ℝ)) ^ j ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj) (by positivity)).trans
      (typeILogLongCutoff_derivative_constant_M26 hN)
  calc
    _ ≤ ((30).factorial : ℝ) * (1 + |Real.log u|) *
        (2 + 8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M) ^ j :=
      typeILogLongCutoff_normalized_raw_bound DICutoff.order j hj (by norm_num [DICutoff.order]) hw hM0 hu0 hMu L R
    _ ≤ ((30).factorial : ℝ) * (1 + |Real.log u|) *
        ((2 + 8 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent) ^ j := by gcongr
    _ = (((30).factorial : ℝ) * (2 + 8 * (DICutoff.order + 1 : ℝ)) ^ j) *
        (1 + |Real.log u|) * N ^ ((j : ℝ) * typeISmoothingExponent) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le]
      rw [mul_comm typeISmoothingExponent (j : ℝ)]
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((30 : ℝ) * typeISmoothingExponent) := by
      apply mul_le_mul
        (mul_le_mul hconst hlog (by positivity) (by positivity)) _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hh : (j : ℝ) ≤ 30 := by exact_mod_cast hj
      exact mul_le_mul_of_nonneg_right hh (by norm_num [typeISmoothingExponent])
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

theorem typeILogSmoothing_derivative_cost_lt_source_margin :
    (30 : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18 < DispersionExponents.tau / 2 := by
  norm_num [typeISmoothingExponent, DispersionExponents.tau]

end

end Erdos287.PairPrimeMoment
