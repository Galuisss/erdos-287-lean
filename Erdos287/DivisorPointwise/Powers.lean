import Erdos287.DivisorPointwise

/-! Uniform fixed-order divisor losses at the same explicit quarter threshold. -/

namespace Erdos287

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem divisor_pow_le_tiny_rpow_of_budget_M26 {X : ℝ}
    (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X) {n : ℕ} (hn : 0 < n)
    (hnX : (n : ℝ) ≤ X ^ 3) {J : ℕ} (hbudget : 4 * J * 10 ^ 18 ≤ sieveDimension ^ 8) :
    (n.divisors.card : ℝ) ^ J ≤ X ^ (1 / (10 : ℝ) ^ 18) := by
  by_cases hJ : J = 0
  · subst J
    exact (show 1 ≤ X ^ (1 / (10 : ℝ) ^ 18) from Real.one_le_rpow
      ((one_le_log_of_M26_quarter_le hX).trans (Real.log_le_self (pos_of_M26_quarter_le hX).le))
      (by positivity))
  · let r := 4 * J * 10 ^ 18
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hcard := divisor_card_le_scale_rpow_M26 hX hn hnX hr0 hbudget
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) hcard J
    have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
    have heq : (4 / (r : ℝ)) * (J : ℝ) = 1 / (10 : ℝ) ^ 18 := by
      dsimp [r]
      push_cast
      field_simp
      ring
    rw [← Real.rpow_mul_natCast (pos_of_M26_quarter_le hX).le, heq] at hp
    exact hp

theorem divisor_pow_le_tiny_rpow_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) {J : ℕ} (hJ : J ≤ sieveDimension) :
    (n.divisors.card : ℝ) ^ J ≤ X ^ (1 / (10 : ℝ) ^ 18) := by
  apply divisor_pow_le_tiny_rpow_of_budget_M26 hX hn hnX
  have hk : 1000 ≤ sieveDimension := by
    have hgeneric (e : ℕ) (he : 10 ≤ e) : 1000 ≤ 26 * 2 ^ e :=
      (by norm_num : 1000 ≤ 26 * (2 : ℕ) ^ 10).trans
        (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) he))
    unfold sieveDimension
    exact hgeneric 16000000 (by decide)
  have hseven : 4 * 10 ^ 18 ≤ sieveDimension ^ 7 :=
    (by norm_num : 4 * 10 ^ 18 ≤ (1000 : ℕ) ^ 7).trans (Nat.pow_le_pow_left hk 7)
  calc
    4 * J * 10 ^ 18 = J * (4 * 10 ^ 18) := by ring
    _ ≤ sieveDimension * sieveDimension ^ 7 := Nat.mul_le_mul hJ hseven
    _ = _ := by rw [← pow_succ']

end

end Erdos287
