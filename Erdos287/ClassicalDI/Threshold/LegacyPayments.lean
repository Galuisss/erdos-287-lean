import Erdos287.ClassicalDI.Threshold.ErrorPowers
import Erdos287.DIThreshold
import Erdos287.DivisorPointwise

/-! Universal scalar estimates transported through the proved classical-to-legacy threshold bridge. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount spectralConstant spectralConstantNat

theorem cutoff_constant_le_inner_scale {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) {j : ℕ} (hj : j ≤ 10 ^ 20) :
    (10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j ≤ x :=
  Erdos287.DIThreshold.cutoff_constant_le_M26 (legacy_quarter_le hx) hj

theorem divisor_card_le_tiny_power {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ 3) :
    (n.divisors.card : ℝ) ≤ x ^ (1 / (10 : ℝ) ^ 18) :=
  Erdos287.divisor_card_le_tiny_rpow_M26 (legacy_quarter_le hx) hn hnx

theorem cutoff_cubic_tail_payment {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) {j : ℕ}
    (hj : j ≤ 10 ^ 20) (hj' : 10 ^ 20 ≤ j) :
    ((10 : ℝ) ^ 5 * (16 * ((j : ℝ) + 1)) ^ j) *
      x ^ (18 - ClassicalDI.spectralLoss * (j : ℝ)) ≤ x ^ (-90 : ℝ) := by
  have hx0 := pos_of_quarter_le hx
  have hx1 : 1 ≤ x := by
    have hv := one_le_log_of_quarter_le hx
    exact hv.trans (Real.log_le_self hx0.le)
  calc
    _ ≤ x * x ^ (18 - ClassicalDI.spectralLoss * (j : ℝ)) :=
      mul_le_mul_of_nonneg_right (cutoff_constant_le_inner_scale hx hj) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 + (18 - ClassicalDI.spectralLoss * (j : ℝ))) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have hjR : (100000000000000000000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'
      norm_num only [ClassicalDI.spectralLoss]
      linarith only [hjR]

theorem log_spectralConstant_ge : (10 : ℝ) ^ 25 ≤ Real.log spectralConstant := by
  rw [log_spectralConstant]
  have hp : (2 : ℝ) * 10 ^ 25 ≤ (2 : ℝ) ^ (10 ^ 24) := by
    exact (by norm_num : (2 : ℝ) * 10 ^ 25 ≤ 2 ^ 100).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 10 ^ 24))
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 ^ (10 ^ 24))
  generalize (2 : ℝ) ^ (10 ^ 24 : ℕ) = P at hp hm ⊢
  nlinarith only [hp, hm]

theorem exp_fixed_le_spectralConstant {a : ℝ} (ha : a ≤ (10 : ℝ) ^ 25) :
    Real.exp a ≤ spectralConstant := by
  rw [← Real.exp_log spectralConstant_pos]
  exact Real.exp_le_exp.mpr (ha.trans log_spectralConstant_ge)

theorem exp_oneMillion_le_spectralConstant : Real.exp (1000000 : ℝ) ≤ spectralConstant :=
  exp_fixed_le_spectralConstant (by norm_num)

theorem ten_pow_le_spectralConstant {j : ℕ} (hj : j ≤ 10 ^ 23) :
    (10 : ℝ) ^ j ≤ spectralConstant := by
  apply (Real.log_le_log_iff (by positivity) spectralConstant_pos).mp
  rw [Real.log_pow]
  have hlog : Real.log 10 ≤ 10 := Real.log_le_self (by norm_num)
  have hj' : (j : ℝ) ≤ (10 : ℝ) ^ 23 := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  exact (hm.trans (by nlinarith only [hj'])).trans log_spectralConstant_ge

theorem cutoff_derivative_factors_le_exp :
    ((10 : ℝ) ^ 4 * ((10 : ℝ) ^ 20 + 1)) ^ (2 * 10 ^ 20 : ℕ) *
      ((2 : ℝ) ^ (1000 : ℕ) * ((14 : ℕ).factorial : ℝ) ^ (12 : ℕ)) ≤
      Real.exp ((10 : ℝ) ^ 25) := by
  have hbase : Real.log ((10 : ℝ) ^ 4 * ((10 : ℝ) ^ 20 + 1)) ≤ 250 := by
    have h := Real.log_le_log
      (by positivity : (0 : ℝ) < 10 ^ 4 * ((10 : ℝ) ^ 20 + 1))
      (by norm_num : (10 : ℝ) ^ 4 * ((10 : ℝ) ^ 20 + 1) ≤ 10 ^ 25)
    rw [Real.log_pow] at h
    have h10 : Real.log 10 ≤ 10 := Real.log_le_self (by norm_num)
    norm_num at h ⊢
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf : Real.log ((14 : ℕ).factorial : ℝ) ≤ 100000000000 := by
    have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ ((14 : ℕ).factorial : ℝ))
    norm_num at h ⊢
    linarith
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
  norm_num at hbase hf ⊢
  nlinarith only [hbase, h2, hf]

theorem cutoff_derivative_factors_le_spectralConstant :
    ((10 : ℝ) ^ 4 * ((10 : ℝ) ^ 20 + 1)) ^ (2 * 10 ^ 20 : ℕ) *
      ((2 : ℝ) ^ (1000 : ℕ) * ((14 : ℕ).factorial : ℝ) ^ (12 : ℕ)) ≤ spectralConstant :=
  cutoff_derivative_factors_le_exp.trans (exp_fixed_le_spectralConstant (le_refl _))

end Erdos287.ClassicalDI.Threshold
