import Erdos287.RootDistributionReduction.ModerateTypeI.HighJointDerivatives
import Erdos287.RootDistributionReduction.ModerateTypeI.LogWidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26 DICutoff.order

private theorem factorial_cast_le_pow (K : ℕ) : (K.factorial : ℝ) ≤ (K : ℝ) ^ K := by
  have h : ((K.factorial : ℕ) : ℝ) ≤ ((K ^ K : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow K
  simpa only [Nat.cast_pow] using h

theorem typeIJointCutoff_derivative_scale (r : ℕ) {N : ℝ} (hN0 : 0 < N) (hN1 : 1 ≤ N)
    (M Y : ℕ) (hM : 0 < M) (hY : 0 < Y) (v : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) :
    2 + 8 * (r + 1 : ℝ) * M / typeILongWidth N M + 8 * (r + 1 : ℝ) * M * |v| / typeILongWidth N Y ≤
      (2 + 16 * (r + 1 : ℝ)) * N ^ typeISmoothingExponent := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hwY := typeILongWidth_pos hN0 hY
  have hlarge : 1 ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have heM : (M : ℝ) / typeILongWidth N M = N ^ typeISmoothingExponent := by
    rw [typeILongWidth, Real.rpow_neg hN0.le]
    field_simp
  have heY : (Y : ℝ) / typeILongWidth N Y = N ^ typeISmoothingExponent := by
    rw [typeILongWidth, Real.rpow_neg hN0.le]
    field_simp
  have hvY : (M : ℝ) * |v| / typeILongWidth N Y ≤ N ^ typeISmoothingExponent :=
    (div_le_div_of_nonneg_right hMv hwY.le).trans_eq heY
  have he1 : 8 * (r + 1 : ℝ) * M / typeILongWidth N M = 8 * (r + 1 : ℝ) * N ^ typeISmoothingExponent := by
    rw [mul_div_assoc, heM]
  have he2 : 8 * (r + 1 : ℝ) * M * |v| / typeILongWidth N Y ≤ 8 * (r + 1 : ℝ) * N ^ typeISmoothingExponent := by
    calc
      _ = 8 * (r + 1 : ℝ) * ((M : ℝ) * |v| / typeILongWidth N Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvY (by positivity)
  rw [he1]
  nlinarith only [hlarge, he2]

theorem typeI_high_derivative_constant_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (DICutoff.order.factorial : ℝ) * (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  let C : ℝ := 2 + 16 * (DICutoff.order + 1 : ℝ)
  have hJ : (0 : ℝ) < DICutoff.order := by norm_num [DICutoff.order]
  have hC : 0 < C := by dsimp only [C]; positivity
  have hfact : (DICutoff.order.factorial : ℝ) ≤ (DICutoff.order : ℝ) ^ DICutoff.order := by
    exact factorial_cast_le_pow DICutoff.order
  calc
    _ ≤ (DICutoff.order : ℝ) ^ DICutoff.order * C ^ DICutoff.order :=
      mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = ((DICutoff.order : ℝ) * C) ^ DICutoff.order := (mul_pow _ _ _).symm
    _ ≤ _ := by
      apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hN)
      rw [Real.log_pow, Real.log_mul hJ.ne' hC.ne']
      have hv := log_scale_lower_M26 hN
      have hjlog := Real.log_le_self hJ.le
      have hclog := Real.log_le_self hC.le
      dsimp only [C] at hclog ⊢
      norm_num only [DICutoff.order, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hjlog hclog ⊢
      nlinarith only [hv, hjlog, hclog]

theorem typeILogJointCutoff_high_point_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 0 < M) (hY : 0 < Y)
    (j : ℕ) (hj : j ≤ DICutoff.order) (L R X Z u v : ℝ) (hu : 1 ≤ u)
    (huN : u ≤ N ^ (3 : ℕ)) (hMu : (M : ℝ) ≤ 2 * u) (hMv : (M : ℝ) * |v| ≤ Y) :
    (M : ℝ) ^ j * |iteratedDeriv j (fun x ↦ typeILogJointCutoff DICutoff.order
      (typeILongWidth N M) (typeILongWidth N Y) L R X Z x v) u| ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hwM := typeILongWidth_pos hN0 hM
  have hwY := typeILongWidth_pos hN0 hY
  have hlarge : 1 ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have heM : (M : ℝ) / typeILongWidth N M = N ^ typeISmoothingExponent := by
    rw [typeILongWidth, Real.rpow_neg hN0.le]
    field_simp
  have heY : (Y : ℝ) / typeILongWidth N Y = N ^ typeISmoothingExponent := by
    rw [typeILongWidth, Real.rpow_neg hN0.le]
    field_simp
  have hvY : (M : ℝ) * |v| / typeILongWidth N Y ≤ N ^ typeISmoothingExponent :=
    (div_le_div_of_nonneg_right hMv hwY.le).trans_eq heY
  have hscale : 2 + 8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M +
      8 * (DICutoff.order + 1 : ℝ) * M * |v| / typeILongWidth N Y ≤
        (2 + 16 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by
    have he1 : 8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M =
        8 * (DICutoff.order + 1 : ℝ) * N ^ typeISmoothingExponent := by rw [mul_div_assoc, heM]
    have he2 : 8 * (DICutoff.order + 1 : ℝ) * M * |v| / typeILongWidth N Y ≤
        8 * (DICutoff.order + 1 : ℝ) * N ^ typeISmoothingExponent := by
      calc
        _ = 8 * (DICutoff.order + 1 : ℝ) * ((M : ℝ) * |v| / typeILongWidth N Y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hvY (by positivity)
    rw [he1]
    nlinarith only [hlarge, he2]
  have hlog : 1 + |Real.log u| ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    rw [abs_of_nonneg (Real.log_nonneg hu)]
    have hl := Real.log_le_log (by linarith : 0 < u) huN
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [hl, one_le_log_of_M26_quarter_le hN]
  have hconst : (DICutoff.order.factorial : ℝ) * (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ j ≤
      N ^ (1 / (10 : ℝ) ^ 18) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj) (by positivity)).trans
      (typeI_high_derivative_constant_M26 hN)
  calc
    _ ≤ (DICutoff.order.factorial : ℝ) * (1 + |Real.log u|) *
        (2 + 8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M +
          8 * (DICutoff.order + 1 : ℝ) * M * |v| / typeILongWidth N Y) ^ j :=
      typeILogJointCutoff_normalized_raw_bound DICutoff.order DICutoff.order j hj (Nat.le_succ _)
        hwM hwY hM0 (by linarith) hMu L R X Z v
    _ ≤ (DICutoff.order.factorial : ℝ) * (1 + |Real.log u|) *
        ((2 + 16 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent) ^ j := by gcongr
    _ = ((DICutoff.order.factorial : ℝ) * (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ j) *
        (1 + |Real.log u|) * N ^ ((j : ℝ) * typeISmoothingExponent) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, mul_comm typeISmoothingExponent (j : ℝ)]
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((j : ℝ) * typeISmoothingExponent) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

theorem typeIJointCutoff_high_point_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M Y : ℕ) (hM : 0 < M) (hY : 0 < Y)
    (j : ℕ) (hj : j ≤ DICutoff.order) (L R X Z u v : ℝ) (hMv : (M : ℝ) * |v| ≤ Y) :
    (M : ℝ) ^ j * |iteratedDeriv j (fun x ↦ typeIJointCutoff DICutoff.order
      (typeILongWidth N M) (typeILongWidth N Y) L R X Z x v) u| ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hwM := typeILongWidth_pos hN0 hM
  have hwY := typeILongWidth_pos hN0 hY
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hscale := typeIJointCutoff_derivative_scale DICutoff.order hN0 hN1 M Y hM hY v hMv
  have hscale' : 8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M +
      8 * (DICutoff.order + 1 : ℝ) * M * |v| / typeILongWidth N Y ≤
        (2 + 16 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by linarith only [hscale]
  have hfac : (1 : ℝ) ≤ DICutoff.order.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos DICutoff.order)
  have hconst : (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ j ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ (DICutoff.order.factorial : ℝ) * (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ j :=
        le_mul_of_one_le_left (by positivity) hfac
      _ ≤ (DICutoff.order.factorial : ℝ) * (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ DICutoff.order :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj) (by positivity)
      _ ≤ _ := typeI_high_derivative_constant_M26 hN
  calc
    _ ≤ (8 * (DICutoff.order + 1 : ℝ) * M / typeILongWidth N M +
        8 * (DICutoff.order + 1 : ℝ) * M * |v| / typeILongWidth N Y) ^ j :=
      typeIJointCutoff_normalized_raw_bound DICutoff.order j (hj.trans (Nat.le_succ _)) hwM hwY hM0.le L R X Z u v
    _ ≤ ((2 + 16 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent) ^ j := by gcongr
    _ = (2 + 16 * (DICutoff.order + 1 : ℝ)) ^ j * N ^ ((j : ℝ) * typeISmoothingExponent) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, mul_comm typeISmoothingExponent (j : ℝ)]
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((j : ℝ) * typeISmoothingExponent) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
