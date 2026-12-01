import Erdos287.ClassicalDI.Tests.LevelFourier

namespace Erdos287.ClassicalDI.Tests
noncomputable section
open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology

theorem levelFourierBudget_eight_le : levelFourierBudget 8 ≤ 1000000000000000000000000 := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 8 ≤ (8 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 8)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (pow_pos hc0 8)).mpr (one_le_pow₀ hc)
  have h0 := levelWeight_deriv_l1_bound 0 (by norm_num : 0 ≤ 12)
  have h8 := levelWeight_deriv_l1_bound 8 (by norm_num : 8 ≤ 12)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold levelFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 8) * (2 + 1 * (2 * (100 : ℝ) ^ 8)) := by gcongr
    _ ≤ _ := by norm_num

theorem levelFourierDensity_sixth_integrable :
    Integrable (fun s : ℝ => (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by
  have hm : Continuous (fun s : ℝ => (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) :=
    ((continuous_const.add continuous_abs).pow 6).mul levelFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 7 * levelFourierBudget 8)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
  calc
    _ ≤ (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ := by
      rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 6) (norm_nonneg (levelFourierDensity s)))]
    _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖levelFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (levelFourierDensity_weighted_bound 8 s) (by positivity)

theorem levelFourierDensity_sixth_moment_le :
    (∫ s : ℝ, (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) ≤ 1000000000000000000000000000000 := by
  have hpoint (s : ℝ) : (1 + |s|) ^ 6 * ‖levelFourierDensity s‖ ≤
      ((2 : ℝ) ^ 7 * 1000000000000000000000000) * (1 + s ^ 2)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
    have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
    have hh := (levelFourierDensity_weighted_bound 8 s).trans levelFourierBudget_eight_le
    calc
      _ ≤ (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ := by
        rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 6) (norm_nonneg (levelFourierDensity s)))]
      _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖levelFourierDensity s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ∫ s : ℝ, ((2 : ℝ) ^ 7 * 1000000000000000000000000) * (1 + s ^ 2)⁻¹ :=
      integral_mono levelFourierDensity_sixth_integrable (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = ((2 : ℝ) ^ 7 * 1000000000000000000000000) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]

end
end Erdos287.ClassicalDI.Tests
