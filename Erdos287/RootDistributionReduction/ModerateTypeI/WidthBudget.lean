import Erdos287.RootDistributionReduction.ModerateTypeI.HBLongSmoothing
import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffDerivatives

namespace Erdos287.PairPrimeMoment

noncomputable section

def typeISmoothingExponent : ℝ := 1 / 10 ^ 14

def typeILongWidth (N : ℝ) (M : ℕ) : ℝ := (M : ℝ) * N ^ (-typeISmoothingExponent)

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILongWidth_pos {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 0 < M) :
    0 < typeILongWidth N M := mul_pos (by exact_mod_cast hM) (Real.rpow_pos_of_pos hN _)

theorem typeILongWidth_boundary_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {M Y : ℕ}
    (hM : N ^ (1 / 4 : ℝ) ≤ M) (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    N ^ (7 / (10 : ℝ) ^ 18) * (2 * typeILongWidth N M + 2) * ((Y : ℝ) / M) ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := (Real.rpow_pos_of_pos hN0 _).trans_le hM
  have hsmall : N ^ typeISmoothingExponent ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent] : typeISmoothingExponent ≤ 1 / 4)).trans hM
  have hw1 : 1 ≤ typeILongWidth N M := by
    calc
      1 = N ^ typeISmoothingExponent * N ^ (-typeISmoothingExponent) := by
        rw [← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  have h4 : (4 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  calc
    _ ≤ N ^ (7 / (10 : ℝ) ^ 18) * (4 * typeILongWidth N M) * ((Y : ℝ) / M) := by
      gcongr
      linarith only [hw1]
    _ = 4 * N ^ (7 / (10 : ℝ) ^ 18) * N ^ (-typeISmoothingExponent) * Y := by
      unfold typeILongWidth
      field_simp
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (7 / (10 : ℝ) ^ 18) *
        N ^ (-typeISmoothingExponent) * N ^ (1 + 1 / (10 : ℝ) ^ 18) := by gcongr
    _ = N ^ (1 + 9 / (10 : ℝ) ^ 18 - typeISmoothingExponent) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

theorem typeILongCutoff_derivative_constant_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (8 * (DICutoff.order + 1 : ℝ)) ^ 30 ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hc : (8 * (DICutoff.order + 1 : ℝ)) ^ 30 ≤ (10 : ℝ) ^ 660 := by
    calc
      _ ≤ ((10 : ℝ) ^ 22) ^ 30 := pow_le_pow_left₀ (by positivity) (by norm_num [DICutoff.order]) 30
      _ = _ := by rw [← pow_mul]
  apply hc.trans
  apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hN)
  rw [Real.log_pow]
  have hv := log_scale_lower_M26 hN
  have hl := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)
  norm_num only [Nat.cast_ofNat]
  nlinarith only [hv, hl]

theorem typeILongCutoff_normalized_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M : ℕ) (hM : 0 < M)
    (j : ℕ) (hj : j ≤ 30) (L R u : ℝ) :
    (M : ℝ) ^ j * |iteratedDeriv j (typeILongCutoff DICutoff.order (typeILongWidth N M) L R) u| ≤
      N ^ ((30 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hw := typeILongWidth_pos hN0 hM
  have horder : j ≤ DICutoff.order + 1 := hj.trans (by norm_num [DICutoff.order])
  have hc : (8 * (DICutoff.order + 1 : ℝ)) ^ j ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj).trans (typeILongCutoff_derivative_constant_M26 hN)
  calc
    _ ≤ (M : ℝ) ^ j * (8 * (DICutoff.order + 1 : ℝ) / typeILongWidth N M) ^ j :=
      mul_le_mul_of_nonneg_left (typeILongCutoff_derivative_bound DICutoff.order j horder hw L R u) (by positivity)
    _ = (8 * (DICutoff.order + 1 : ℝ)) ^ j * N ^ ((j : ℝ) * typeISmoothingExponent) := by
      rw [← mul_pow, typeILongWidth, Real.rpow_neg hN0.le]
      rw [show (M : ℝ) * (8 * (DICutoff.order + 1 : ℝ) / ((M : ℝ) * (N ^ typeISmoothingExponent)⁻¹)) =
        (8 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent by field_simp]
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le]
      congr 2
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((30 : ℝ) * typeISmoothingExponent) := by
      apply mul_le_mul hc _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hh : (j : ℝ) ≤ 30 := by exact_mod_cast hj
      exact mul_le_mul_of_nonneg_right hh (by norm_num [typeISmoothingExponent])
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem typeISmoothing_derivative_cost_lt_source_margin :
    (30 : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18 < DispersionExponents.tau / 2 := by
  norm_num [typeISmoothingExponent, DispersionExponents.tau]

end

end Erdos287.PairPrimeMoment
