import Erdos287.AffineDivisorMean.DispersionMean

/-! Symbolic exponent budgets for the B5 divisor mean. -/

namespace Erdos287.AffineDivisorMean

theorem b5_exponent_budget (k m H j : ℕ) (hk : 26 ≤ k) (hm : m ≤ k) (hH : H ≤ k) (hj : j ≤ 2 * k) :
    let t := (m * (H * j) + 1) * j
    let p := H + 2 * t
    m * (H * j) ≤ k ^ 6 ∧ 8 * t ≤ (2 : ℕ) ^ (k ^ 8) ∧
      18 + 4 * k ^ 3 ≤ (2 : ℕ) ^ (k ^ 8) ∧
        2 * 2 ^ (m * (H * j)) + 2 * 2 ^ p ≤ (2 : ℕ) ^ (k ^ 8) := by
  dsimp only
  let t := (m * (H * j) + 1) * j
  let p := H + 2 * t
  have hk1 : 1 ≤ k := by omega
  have hk2 : 40 ≤ k ^ 2 := by
    calc
      40 ≤ 26 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hk 2
  have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk1
  have hk3bound : 2 * k ^ 3 ≤ k ^ 4 := by
    have hh := Nat.mul_le_mul_right (k ^ 3) (show 2 ≤ k by omega)
    simpa only [pow_succ, mul_comm] using hh
  have hk46 : k ^ 4 ≤ k ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk56 : k ^ 5 ≤ k ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk68 : k ^ 6 ≤ k ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hHj : H * j ≤ 2 * k ^ 2 := by nlinarith [Nat.mul_le_mul hH hj]
  have hn : m * (H * j) ≤ 2 * k ^ 3 := by
    have hh := Nat.mul_le_mul hm hHj
    nlinarith only [hh]
  have ht : t ≤ 5 * k ^ 4 := by
    have hh := Nat.mul_le_mul (Nat.add_le_add_right hn 1) hj
    have hk13 : k ≤ k ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 3)
    have hk14 : 2 * k ≤ k ^ 4 := (Nat.mul_le_mul_left 2 hk13).trans hk3bound
    dsimp [t]
    nlinarith only [hh, hk14]
  have h8t : 8 * t ≤ k ^ 6 := by
    have hh : 40 * k ^ 4 ≤ k ^ 6 := by
      calc
        _ ≤ k ^ 2 * k ^ 4 := Nat.mul_le_mul_right _ hk2
        _ = _ := by rw [← pow_add]
    omega
  have hp : p ≤ k ^ 6 := by
    dsimp [p]
    have hk14 : k ≤ k ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hk1 (by norm_num : 1 ≤ 4)
    have hh : 11 * k ^ 4 ≤ k ^ 6 := by
      calc
        _ ≤ k ^ 2 * k ^ 4 := Nat.mul_le_mul_right _ (by omega : 11 ≤ k ^ 2)
        _ = _ := by rw [← pow_add]
    omega
  have hconst : 18 + 4 * k ^ 3 ≤ k ^ 5 := by
    have hh : 40 * k ^ 3 ≤ k ^ 5 := by
      calc
        _ ≤ k ^ 2 * k ^ 3 := Nat.mul_le_mul_right _ hk2
        _ = _ := by rw [← pow_add]
    omega
  have hB : k ^ 6 ≤ 2 ^ (k ^ 8) := (Nat.le_of_lt (Nat.lt_two_pow_self (n := k ^ 6))).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk68)
  have hn6 := hn.trans (hk3bound.trans hk46)
  refine ⟨hn6, h8t.trans hB, (hconst.trans hk56).trans hB, ?_⟩
  have he := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hn6
  have he' := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hp
  change 2 * 2 ^ (m * (H * j)) + 2 * 2 ^ p ≤ 2 ^ (k ^ 8)
  have hk6 : 1 ≤ k ^ 6 := one_le_pow₀ hk1
  have h4 : 4 * k ^ 6 ≤ k ^ 8 := by
    calc
      _ ≤ k ^ 2 * k ^ 6 := Nat.mul_le_mul_right _ (by omega : 4 ≤ k ^ 2)
      _ = _ := by rw [← pow_add]
  calc
    _ ≤ 4 * 2 ^ (k ^ 6) := by omega
    _ = 2 ^ (k ^ 6 + 2) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)

end Erdos287.AffineDivisorMean
