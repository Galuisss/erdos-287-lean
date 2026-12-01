import Erdos287.ClassicalDI.IntervalMean.DivisorMaximum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit absorption of the divisor maxima and regular initial terms. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] initialConstant divisorConstant d epsilon v

theorem divisorConstant_pos : 0 < divisorConstant := by
  unfold divisorConstant
  positivity

theorem one_le_divisorConstant : 1 ≤ divisorConstant := by
  unfold divisorConstant
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem one_add_log_le_small_power {K : ℝ} (hK : 1 ≤ K) :
    1 + Real.log K ≤ K ^ v / v := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hv := v_pos
  have hv1 : v ≤ 1 := by norm_num [v]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK0 v)
  rw [Real.log_rpow hK0] at h
  apply (le_div_iff₀ hv).mpr
  nlinarith

theorem divisor_maximum_product_le {K : ℕ} (hK : 1 ≤ K) :
    (divisorMaximum K : ℝ) * (divisorMaximum (5 * K ^ 2) : ℝ) ≤
      5 * divisorConstant ^ (2 : ℕ) * (K : ℝ) ^ (6 * v) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hC := divisorConstant_pos
  have hD1 := divisorMaximum_le_small_power K
  have hD2 := divisorMaximum_le_small_power (5 * K ^ 2)
  have h5 : (5 : ℝ) ^ (2 * v) ≤ 5 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5)
        (by norm_num [v] : 2 * v ≤ 1)
  have hsq : ((K : ℝ) ^ (2 : ℕ)) ^ (2 * v) = (K : ℝ) ^ (4 * v) := by
    rw [← Real.rpow_natCast_mul hK0.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have harg : (((5 * K ^ 2 : ℕ) : ℝ)) ^ (2 * v) ≤ 5 * (K : ℝ) ^ (4 * v) := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg (K : ℝ)), hsq]
    exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hK0.le _)
  have hD2' : (divisorMaximum (5 * K ^ 2) : ℝ) ≤ 5 * divisorConstant * (K : ℝ) ^ (4 * v) := by
    apply hD2.trans
    have h := mul_le_mul_of_nonneg_left harg hC.le
    nlinarith only [h]
  calc
    _ ≤ (divisorConstant * (K : ℝ) ^ (2 * v)) *
        (5 * divisorConstant * (K : ℝ) ^ (4 * v)) :=
      mul_le_mul hD1 hD2' (Nat.cast_nonneg _) (by positivity)
    _ = 5 * divisorConstant ^ (2 : ℕ) * ((K : ℝ) ^ (2 * v) * (K : ℝ) ^ (4 * v)) := by ring
    _ = _ := by rw [← Real.rpow_add hK0, show 2 * v + 4 * v = 6 * v by ring]

theorem small_power_of_box_scale {Z : ℝ} (hZ : 1 ≤ Z) {K : ℕ} (hK : 1 ≤ K)
    (hKZ : (K : ℝ) ≤ 2000000 * Z) :
    (K : ℝ) ^ (8 * v) ≤ 2000000 * Z ^ epsilon := by
  have hv := v_pos
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hconst : (2000000 : ℝ) ^ (8 * v) ≤ 2000000 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2000000)
        (by norm_num [v] : 8 * v ≤ 1)
  calc
    _ ≤ (2000000 * Z) ^ (8 * v) := Real.rpow_le_rpow (Nat.cast_nonneg _) hKZ (by positivity)
    _ = (2000000 : ℝ) ^ (8 * v) * Z ^ (8 * v) := Real.mul_rpow (by norm_num) hZ0
    _ ≤ 2000000 * Z ^ epsilon := mul_le_mul hconst
      (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num [v, epsilon, d]))
      (Real.rpow_nonneg hZ0 _) (by norm_num)

theorem divisor_logarithmic_initial_absorption {Z : ℝ} (hZ : 1 ≤ Z) {K : ℕ}
    (hK : 1 ≤ K) (hKZ : (K : ℝ) ≤ 2000000 * Z) :
    (10 : ℝ) ^ (40 : ℕ) * (divisorMaximum K : ℝ) * (divisorMaximum (5 * K ^ 2) : ℝ) *
        (1 + Real.log K) ^ (2 : ℕ) ≤ (initialConstant / 1000) * Z ^ epsilon := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hv := v_pos
  have hC := divisorConstant_pos
  have hlog0 : 0 ≤ 1 + Real.log (K : ℝ) := by linarith [Real.log_nonneg hK1]
  have hlogsq : (1 + Real.log (K : ℝ)) ^ (2 : ℕ) ≤ (K : ℝ) ^ (2 * v) / v ^ (2 : ℕ) := by
    have hs := pow_le_pow_left₀ hlog0 (one_add_log_le_small_power hK1) 2
    rw [div_pow, ← Real.rpow_mul_natCast hK0.le] at hs
    norm_num only [Nat.cast_ofNat] at hs
    simpa only [show v * 2 = 2 * v by ring] using hs
  have hp := divisor_maximum_product_le hK
  have hZpow : 0 ≤ Z ^ epsilon := Real.rpow_nonneg (zero_le_one.trans hZ) _
  have hrough : (10 : ℝ) ^ (40 : ℕ) * (divisorMaximum K : ℝ) *
      (divisorMaximum (5 * K ^ 2) : ℝ) * (1 + Real.log K) ^ (2 : ℕ) ≤
        ((10 : ℝ) ^ (47 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) * Z ^ epsilon := by
    calc
      _ ≤ (10 : ℝ) ^ (40 : ℕ) * (5 * divisorConstant ^ (2 : ℕ) * (K : ℝ) ^ (6 * v)) *
          ((K : ℝ) ^ (2 * v) / v ^ (2 : ℕ)) := by
        have hm := mul_le_mul hp hlogsq (sq_nonneg (1 + Real.log (K : ℝ))) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10 ^ (40 : ℕ))
        nlinarith only [hh]
      _ = (5 * (10 : ℝ) ^ (40 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) *
          (K : ℝ) ^ (8 * v) := by
        rw [show (10 : ℝ) ^ (40 : ℕ) * (5 * divisorConstant ^ (2 : ℕ) * (K : ℝ) ^ (6 * v)) *
            ((K : ℝ) ^ (2 * v) / v ^ (2 : ℕ)) =
          (5 * (10 : ℝ) ^ (40 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) *
            ((K : ℝ) ^ (6 * v) * (K : ℝ) ^ (2 * v)) by ring]
        rw [← Real.rpow_add hK0, show 6 * v + 2 * v = 8 * v by ring]
      _ ≤ (5 * (10 : ℝ) ^ (40 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) *
          (2000000 * Z ^ epsilon) :=
        mul_le_mul_of_nonneg_left (small_power_of_box_scale hZ hK hKZ) (by positivity)
      _ = _ := by ring
  have hcoef : (10 : ℝ) ^ (50 : ℕ) / v ^ (2 : ℕ) ≤ (10 ^ 8 / v) ^ (20 : ℕ) := by norm_num [v]
  have he : 1 ≤ Real.exp (10 ^ 9 : ℝ) := Real.one_le_exp (by positivity)
  have hpaid : 1000 * (((10 : ℝ) ^ (47 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ)) ≤
      initialConstant := by
    calc
      _ = ((10 : ℝ) ^ (50 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) := by ring
      _ ≤ (10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ ≤ Real.exp (10 ^ 9) * (10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) he) (sq_nonneg _)
      _ ≤ initialConstant := initialConstant_covers_divisors
  have hc : ((10 : ℝ) ^ (47 : ℕ) / v ^ (2 : ℕ)) * divisorConstant ^ (2 : ℕ) ≤ initialConstant / 1000 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr (by nlinarith only [hpaid])
  exact hrough.trans (mul_le_mul_of_nonneg_right hc hZpow)

theorem exp_initial_le_initialConstant : Real.exp (10 ^ 9 : ℝ) ≤ initialConstant := by
  have hB : 1 ≤ (10 ^ 8 / v) ^ (20 : ℕ) := one_le_pow₀ (by norm_num [v])
  have hC : 1 ≤ divisorConstant ^ (2 : ℕ) := one_le_pow₀ one_le_divisorConstant
  calc
    _ ≤ Real.exp (10 ^ 9 : ℝ) * ((10 ^ 8 / v) ^ (20 : ℕ) * divisorConstant ^ (2 : ℕ)) :=
      le_mul_of_one_le_right (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hB hC)
    _ = _ := by ring
    _ ≤ initialConstant := initialConstant_covers_divisors

theorem regular_initial_absorption :
    64 * (10 : ℝ) ^ (15 : ℕ) * Real.exp 301200 / epsilon ≤ initialConstant / 2 := by
  have heps := epsilon_pos
  have hp : 0 < 128 * (10 : ℝ) ^ (15 : ℕ) / epsilon := by positivity
  have hnum : 128 * (10 : ℝ) ^ (15 : ℕ) / epsilon ≤ (10 : ℝ) ^ (34 : ℕ) := by
    norm_num [epsilon, d]
  have hsmall : 128 * (10 : ℝ) ^ (15 : ℕ) / epsilon ≤ Real.exp 1000 := by
    apply (Real.log_le_log_iff hp (Real.exp_pos 1000)).mp
    rw [Real.log_exp]
    calc
      _ ≤ Real.log ((10 : ℝ) ^ (34 : ℕ)) := Real.log_le_log hp hnum
      _ = 34 * Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 1000 := by linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 10)]
  have hpaid : 2 * (64 * (10 : ℝ) ^ (15 : ℕ) * Real.exp 301200 / epsilon) ≤ initialConstant := by
    calc
      _ = (128 * (10 : ℝ) ^ (15 : ℕ) / epsilon) * Real.exp 301200 := by ring
      _ ≤ Real.exp 1000 * Real.exp 301200 := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
      _ = Real.exp 302200 := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (10 ^ 9) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ initialConstant := exp_initial_le_initialConstant
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by nlinarith only [hpaid])

end

end Erdos287.ClassicalDI.IntervalMean
