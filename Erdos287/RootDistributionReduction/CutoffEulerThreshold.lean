import Erdos287.RootDistributionReduction.CutoffEulerBounds
import Erdos287.RootDistributionReduction.PoissonPlaneDerivatives

namespace Erdos287.PairPrimeMoment

noncomputable section

open scoped SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem cutoffEulerBudget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    4 * cutoffEulerBudget DICutoff.order ≤ N ^ (2 * DITail.omega) := by
  have hN0 := pos_of_M26_quarter_le hN
  calc
    _ ≤ ((10 : ℝ) ^ (256 : ℕ)) ^ 2 := by norm_num [cutoffEulerBudget, DICutoff.order]
    _ ≤ (N ^ DITail.omega) ^ 2 := pow_le_pow_left₀ (by positivity)
      (fixed_plane_derivative_constant_M26 hN) 2
    _ = _ := by rw [← Real.rpow_mul_natCast hN0.le]; congr 1; ring

theorem cutoffFourier_log_global_weighted_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {j : ℕ} (hj : j ≤ 10) (a u : ℝ) :
    (1 + |a * Real.exp u|) ^ 2 *
      ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp v)) u‖ ≤
        N ^ (2 * DITail.omega) :=
  (cutoffFourier_log_derivative_global DICutoff.order (by norm_num [DICutoff.order]) j hj a u).trans
    (cutoffEulerBudget_M26 hN)

theorem cutoffFourier_log_global_decay_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {j : ℕ} (hj : j ≤ 10) (a u : ℝ) :
    ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp v)) u‖ ≤
      N ^ (2 * DITail.omega) / (1 + |a * Real.exp u|) ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + |a * Real.exp u|))).mpr
  simpa only [mul_comm] using cutoffFourier_log_global_weighted_M26 hN hj a u

/-- A bounded logarithmic change preserves the natural frequency gain. -/
theorem cutoffFourier_log_scale_decay_M26 {N a u : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {j : ℕ} (hj : j ≤ 10) (hu : -10 ≤ u) :
    ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp v)) u‖ ≤
      N ^ (3 * DITail.omega) / (1 + |a|) ^ 2 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hE : 1 ≤ Real.exp 10 := Real.one_le_exp_iff.mpr (by norm_num)
  have hEu : 1 ≤ Real.exp 10 * Real.exp u := by
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hscale : 1 + |a| ≤ Real.exp 10 * (1 + |a * Real.exp u|) := by
    have hh := mul_le_mul_of_nonneg_left hEu (abs_nonneg a)
    rw [abs_mul, abs_of_pos (Real.exp_pos u)]
    nlinarith only [hE, hh]
  have hEE : (Real.exp 10) ^ 2 ≤ N ^ DITail.omega := by
    have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 20
    rw [← Real.exp_nat_mul] at hh
    have he : (Real.exp 10) ^ 2 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have hhh : Real.exp 20 ≤ (3 : ℝ) ^ (20 : ℕ) := by
      simpa only [Nat.cast_ofNat, mul_one] using hh
    exact hhh.trans ((by norm_num : (3 : ℝ) ^ (20 : ℕ) ≤ 10 ^ 256).trans
      (fixed_plane_derivative_constant_M26 hN))
  apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + |a|))).mpr
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale 2)
    (norm_nonneg (iteratedDeriv j (fun v : ℝ ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * Real.exp v)) u))
  rw [mul_pow] at hm
  have hw := mul_le_mul_of_nonneg_left (cutoffFourier_log_global_weighted_M26 hN hj a u)
    (sq_nonneg (Real.exp 10))
  calc
    _ ≤ (Real.exp 10) ^ 2 * N ^ (2 * DITail.omega) := by nlinarith only [hm, hw]
    _ ≤ N ^ DITail.omega * N ^ (2 * DITail.omega) := mul_le_mul_of_nonneg_right hEE (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem natural_frequency_gain_le {P₀ P : ℝ} (hP₀ : 0 < P₀) (hP : 0 < P) :
    ((1 + |P / P₀|) ^ 2)⁻¹ ≤ min 1 ((P₀ / P) ^ 2) := by
  have ha : 0 < P / P₀ := div_pos hP hP₀
  rw [abs_of_pos ha]
  apply le_min
  · apply inv_le_one₀ (sq_pos_of_pos (by positivity)) |>.mpr
    nlinarith [ha]
  · have hh : (P / P₀) ^ 2 ≤ (1 + P / P₀) ^ 2 := by nlinarith [ha]
    calc
      _ ≤ ((P / P₀) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos ha) hh
      _ = _ := by field_simp

/-- The natural Poisson length remains effective when it is below one. -/
theorem cutoffFourier_log_natural_gain_M26 {N P₀ P u : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hP₀ : 0 < P₀) (hP : 0 < P)
    {j : ℕ} (hj : j ≤ 10) (hu : -10 ≤ u) :
    ‖iteratedDeriv j (fun v : ℝ ↦ 𝓕 (DICutoff.schwartzPhi DICutoff.order) ((P / P₀) * Real.exp v)) u‖ ≤
      N ^ (3 * DITail.omega) * min 1 ((P₀ / P) ^ 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  apply (cutoffFourier_log_scale_decay_M26 hN hj hu).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (natural_frequency_gain_le hP₀ hP) (by positivity)

end

end Erdos287.PairPrimeMoment
