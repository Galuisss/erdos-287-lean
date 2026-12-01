import Erdos287.FactorableUpper.Separation
import Mathlib.Tactic

/-! The total finite Fourier cost over all Rosser string lengths. -/

namespace Erdos287.FactorableUpper

open Finset

theorem totalFourier_budget (B : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    (∑ j ∈ range (B + 1), (2 * v) ^ j * (15 * v) ^ (2 * j)) ≤ (100 * v) ^ (4 * B) := by
  let A := (2 * v) * (15 * v) ^ 2
  have hv0 : 0 ≤ v := by linarith
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hterm (j : ℕ) : (2 * v) ^ j * (15 * v) ^ (2 * j) = A ^ j := by
    rw [pow_mul, ← mul_pow]
  have hcount : ((B + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := B)))
  have hscale : 2 * A ≤ (100 * v) ^ 4 := by
    have hpow : v ^ 3 ≤ v ^ 4 := pow_le_pow_right₀ hv (by decide)
    calc
      _ = 900 * v ^ 3 := by dsimp [A]; ring
      _ ≤ 900 * v ^ 4 := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 100000000 * v ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  simp_rw [hterm]
  calc
    _ ≤ ∑ _j ∈ range (B + 1), A ^ B := by
      apply sum_le_sum
      intro j hj
      exact pow_le_pow_right₀ hA (by have := mem_range.mp hj; omega)
    _ = ((B + 1 : ℕ) : ℝ) * A ^ B := by simp
    _ ≤ (2 : ℝ) ^ B * A ^ B := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (2 * A) ^ B := (mul_pow _ _ _).symm
    _ ≤ ((100 * v) ^ 4) ^ B := pow_le_pow_left₀ (by positivity) hscale B
    _ = _ := (pow_mul _ _ _).symm

end Erdos287.FactorableUpper
