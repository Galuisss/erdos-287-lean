import Erdos287.RootDistributionReduction.ModerateTypeI.JointLogDerivatives
import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped Topology

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeILongCutoff_log_constant_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ((30).factorial : ℝ) ^ 2 * (24 * (DICutoff.order + 1 : ℝ)) ^ 30 ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hc : ((30).factorial : ℝ) ^ 2 * (24 * (DICutoff.order + 1 : ℝ)) ^ 30 ≤ (10 : ℝ) ^ 770 := by
    calc
      _ ≤ (10 : ℝ) ^ 80 * ((10 : ℝ) ^ 23) ^ 30 := by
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

theorem typeILongCutoff_log_point_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M : ℕ) (hM : 0 < M)
    (j : ℕ) (hj : j ≤ 30) (L R t : ℝ) (ht : Real.exp t ≤ 2 * M) :
    |iteratedDeriv j (fun s ↦ typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp s)) t| ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hw := typeILongWidth_pos hN0 hM
  have hlarge : 1 ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
  have hratio : Real.exp t / typeILongWidth N M ≤ 2 * N ^ typeISmoothingExponent := by
    apply (div_le_div_of_nonneg_right ht hw.le).trans_eq
    rw [typeILongWidth, Real.rpow_neg hN0.le]
    field_simp
  have hc : 8 * (DICutoff.order + 1 : ℝ) * (1 + Real.exp t / typeILongWidth N M) ≤
      (24 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent := by
    have harg : 1 + Real.exp t / typeILongWidth N M ≤ 3 * N ^ typeISmoothingExponent := by linarith only [hratio, hlarge]
    calc
      _ ≤ 8 * (DICutoff.order + 1 : ℝ) * (3 * N ^ typeISmoothingExponent) := by gcongr
      _ = _ := by ring
  have hconst : ((30).factorial : ℝ) ^ 2 * (24 * (DICutoff.order + 1 : ℝ)) ^ j ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [DICutoff.order]) hj) (by positivity)).trans
      (typeILongCutoff_log_constant_M26 hN)
  calc
    _ ≤ ((30).factorial : ℝ) ^ 2 * (8 * (DICutoff.order + 1 : ℝ) *
        (1 + Real.exp t / typeILongWidth N M)) ^ j :=
      typeILongCutoff_log_derivative_bound DICutoff.order j hj (by norm_num [DICutoff.order]) hw L R t
    _ ≤ ((30).factorial : ℝ) ^ 2 * ((24 * (DICutoff.order + 1 : ℝ)) * N ^ typeISmoothingExponent) ^ j := by gcongr
    _ = (((30).factorial : ℝ) ^ 2 * (24 * (DICutoff.order + 1 : ℝ)) ^ j) * N ^ ((j : ℝ) * typeISmoothingExponent) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, mul_comm typeISmoothingExponent (j : ℝ)]
      ring
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ ((j : ℝ) * typeISmoothingExponent) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem typeILongCutoff_log_derivative_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (M : ℕ) (hM : 0 < M)
    (j : ℕ) (hj : j ≤ 30) (L R t : ℝ) (hR : R ≤ 2 * M) :
    |iteratedDeriv j (fun s ↦ typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp s)) t| ≤
      N ^ ((j : ℝ) * typeISmoothingExponent + 1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  by_cases ht : Real.exp t ≤ 2 * M
  · exact typeILongCutoff_log_point_derivative_M26 hN M hM j hj L R t ht
  · have hRt : R < Real.exp t := hR.trans_lt (lt_of_not_ge ht)
    have he : (fun s ↦ typeILongCutoff DICutoff.order (typeILongWidth N M) L R (Real.exp s)) =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Real.continuous_exp.continuousAt.eventually (eventually_gt_nhds hRt)] with s hs
      exact typeILongCutoff_zero_right _ (typeILongWidth_pos hN0 hM) hs.le
    rw [he.iteratedDeriv_eq j]
    simp only [iteratedDeriv_const, ite_self, abs_zero]
    positivity

end

end Erdos287.PairPrimeMoment
