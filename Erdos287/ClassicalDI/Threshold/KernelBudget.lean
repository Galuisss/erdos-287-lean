import Erdos287.ClassicalDI.Threshold.Cost

/-! Dimension-dependent smooth-kernel constants have the same closed common starting point. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount

theorem kernel_order_le_dimension_squared :
    60 * ClassicalDI.sieveDimension + 61 ≤ ClassicalDI.sieveDimension ^ 2 := by
  have hk := ClassicalDI.sieveDimension_ge_145
  have hm := Nat.mul_le_mul_left ClassicalDI.sieveDimension hk
  nlinarith only [hk, hm]

theorem dimension_power_le_fixed_log_budget {m : ℕ} (hm : m ≤ 6) :
    (ClassicalDI.sieveDimension : ℝ) ^ m ≤
      (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6) := by
  have h₁ : ClassicalDI.sieveDimension ^ m ≤ ClassicalDI.sieveDimension ^ 6 :=
    Nat.pow_le_pow_right ClassicalDI.sieveDimension_pos hm
  have h₂ : ClassicalDI.sieveDimension ^ 6 ≤ 2 ^ (ClassicalDI.sieveDimension ^ 6) :=
    Nat.lt_two_pow_self.le
  have h₃ : 2 ^ (ClassicalDI.sieveDimension ^ 6) ≤ 2 ^ (3 * ClassicalDI.sieveDimension ^ 6) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h₁.trans (h₂.trans h₃)

private theorem kernel_derivative_log_budget {j : ℕ}
    (hj : j ≤ 60 * ClassicalDI.sieveDimension + 61) :
    j * (4 * (60 * ClassicalDI.sieveDimension + 60) + 4) ≤ ClassicalDI.sieveDimension ^ 3 := by
  have hk := ClassicalDI.sieveDimension_ge_million
  have hj' : j ≤ 121 * ClassicalDI.sieveDimension := by omega
  have hb : 4 * (60 * ClassicalDI.sieveDimension + 60) + 4 ≤
      484 * ClassicalDI.sieveDimension := by omega
  have hm := Nat.mul_le_mul_right (ClassicalDI.sieveDimension ^ 2)
    (show 58564 ≤ ClassicalDI.sieveDimension by omega)
  calc
    _ ≤ (121 * ClassicalDI.sieveDimension) * (484 * ClassicalDI.sieveDimension) := Nat.mul_le_mul hj' hb
    _ = 58564 * ClassicalDI.sieveDimension ^ 2 := by ring
    _ ≤ ClassicalDI.sieveDimension ^ 3 := by convert hm using 1 <;> ring

theorem kernel_chi_derivative_constant_le {j : ℕ}
    (hj : j ≤ 60 * ClassicalDI.sieveDimension + 61) :
    (4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4) ^ j ≤
      Real.exp ((ClassicalDI.sieveDimension : ℝ) ^ 3) := by
  have hb : 0 < 4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4 := by positivity
  apply (Real.log_le_log_iff (pow_pos hb _) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  have hlog := Real.log_le_self hb.le
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  have hbudget : (j : ℝ) * (4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4) ≤
      (ClassicalDI.sieveDimension : ℝ) ^ 3 := by exact_mod_cast kernel_derivative_log_budget hj
  exact hm.trans hbudget

theorem tensor_kernel_derivative_constant_le {j : ℕ}
    (hj : j ≤ 60 * ClassicalDI.sieveDimension + 61) :
    (4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4) ^
      (j * ClassicalDI.sieveDimension) ≤ Real.exp ((ClassicalDI.sieveDimension : ℝ) ^ 4) := by
  have hb : 0 < 4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4 := by positivity
  apply (Real.log_le_log_iff (pow_pos hb _) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  have hlog := Real.log_le_self hb.le
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (j * ClassicalDI.sieveDimension))
  have hbudgetNat := Nat.mul_le_mul_right ClassicalDI.sieveDimension (kernel_derivative_log_budget hj)
  have hbudget : ((j * ClassicalDI.sieveDimension : ℕ) : ℝ) *
      (4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4) ≤
      (ClassicalDI.sieveDimension : ℝ) ^ 4 := by
    have h : (j : ℝ) * (4 * (60 * (ClassicalDI.sieveDimension : ℝ) + 60) + 4) *
        ClassicalDI.sieveDimension ≤ (ClassicalDI.sieveDimension : ℝ) ^ 3 * ClassicalDI.sieveDimension := by
      exact_mod_cast hbudgetNat
    push_cast
    nlinarith only [h]
  exact hm.trans hbudget

theorem dimension_polynomial_polylog_payment {x A : ℝ} {p : ℕ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hA : 1 ≤ A)
    (hlog : Real.log A ≤ (ClassicalDI.sieveDimension : ℝ) ^ 6)
    (hp : p ≤ ClassicalDI.sieveDimension ^ 8) :
    A * (2 + Real.log x) ^ p ≤ x ^ (1 / (10 : ℝ) ^ 12) := by
  apply fixed_polylog_cost_le_tiny_power hx hA
    (hlog.trans (dimension_power_le_fixed_log_budget (le_refl _)))
  exact hp.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem log_dyadic_kernel_constant_le {m : ℕ} (hm : m ≤ 6) :
    Real.log ((2 : ℝ) ^ (ClassicalDI.sieveDimension ^ m)) ≤
      (ClassicalDI.sieveDimension : ℝ) ^ 6 := by
  rw [Real.log_pow]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : ((ClassicalDI.sieveDimension ^ m : ℕ) : ℝ) ≤
      (ClassicalDI.sieveDimension : ℝ) ^ 6 := by
    exact_mod_cast Nat.pow_le_pow_right ClassicalDI.sieveDimension_pos hm
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog).trans hpow

theorem dyadic_kernel_polylog_payment {x : ℝ} {m p : ℕ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hm : m ≤ 6)
    (hp : p ≤ ClassicalDI.sieveDimension ^ 8) :
    (2 : ℝ) ^ (ClassicalDI.sieveDimension ^ m) * (2 + Real.log x) ^ p ≤
      x ^ (1 / (10 : ℝ) ^ 12) :=
  dimension_polynomial_polylog_payment hx (one_le_pow₀ (by norm_num))
    (log_dyadic_kernel_constant_le hm) hp

end Erdos287.ClassicalDI.Threshold
