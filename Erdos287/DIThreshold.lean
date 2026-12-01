import Erdos287.ThresholdBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The fixed tail threshold pays for the full DI cutoff derivative constant. -/

namespace Erdos287.DIThreshold

attribute [local irreducible] sieveDimension M26

theorem cutoff_constant_le_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {j : ℕ} (hj : j ≤ 10 ^ 20) :
    (10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j ≤ X := by
  have hX0 := pos_of_M26_quarter_le hX
  have hv := two_pow_le_log_of_M26_quarter_le (e := 200)
    (by have := threshold_exponent_ge_1024; omega) hX
  have hlarge : (10 : ℝ) ^ 45 ≤ Real.log X := (by norm_num : (10 : ℝ) ^ 45 ≤ 2 ^ 200).trans hv
  have hjR : (j : ℝ) ≤ (10 : ℝ) ^ 20 := by exact_mod_cast hj
  have hbase : (0 : ℝ) < 16 * ((j : ℝ) + 1) := by positivity
  have hbasele : 16 * ((j : ℝ) + 1) ≤ 16 * ((10 : ℝ) ^ 20 + 1) := by linarith
  have hm := mul_le_mul hjR hbasele hbase.le (by positivity : (0 : ℝ) ≤ 10 ^ 20)
  have hlog : Real.log ((10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j) ≤ (10 : ℝ) ^ 45 := by
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hbase.ne'), Real.log_pow]
    have h₁ : Real.log ((10 : ℝ) ^ 5) ≤ (10 : ℝ) ^ 5 := Real.log_le_self (by positivity)
    rw [Real.log_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_self hbase.le) (Nat.cast_nonneg j)
    norm_num at h₁ hm ⊢
    linarith only [h₁, h₂, hm]
  exact (Real.log_le_log_iff (by positivity) hX0).mp (hlog.trans hlarge)

theorem tail_power_budget_M26 {X A : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {j : ℕ} (hj : 10 ^ 20 ≤ j) (hA : A ≤ X) :
    A * X ^ (6 - (j : ℝ) / (10 : ℝ) ^ 18) ≤ X ^ (-90 : ℝ) := by
  have hX0 := pos_of_M26_quarter_le hX
  have hX1 : 1 ≤ X := by
    have hv := one_le_log_of_M26_quarter_le hX
    exact hv.trans (Real.log_le_self hX0.le)
  have hjR : (10 : ℝ) ^ 20 ≤ j := by exact_mod_cast hj
  have hdiv : (97 : ℝ) ≤ (j : ℝ) / (10 : ℝ) ^ 18 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 18)).mpr
    exact (by norm_num : (97 : ℝ) * 10 ^ 18 ≤ 10 ^ 20).trans hjR
  calc
    _ ≤ X * X ^ (6 - (j : ℝ) / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hX0.le _)
    _ = X ^ (1 + (6 - (j : ℝ) / (10 : ℝ) ^ 18)) := by
      rw [Real.rpow_add hX0, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hdiv])

end Erdos287.DIThreshold
