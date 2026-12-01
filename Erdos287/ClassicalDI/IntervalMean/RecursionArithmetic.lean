import Erdos287.ClassicalDI.IntervalMean.Constants
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact scale contraction and the power identity in the classical interval recurrence. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] recursionThreshold recursionExponent exchangeDyadicFactor d

def recursionWeight (L P : ℝ) : ℝ := L ^ (2 - 2 * d) / P
def exchangedLevel (L : ℝ) (i : Fin 18) : ℝ := (2 : ℝ) ^ i.val * L ^ (1 - 2 * d)

theorem recursionThreshold_ge_two : 2 ≤ recursionThreshold := by
  unfold recursionThreshold
  have hn : 1 ≤ recursionExponent := by unfold recursionExponent; norm_num
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn

theorem recursion_level_shrinks {L : ℝ} (hL : recursionThreshold ≤ L) (i : Fin 18) :
    exchangedLevel L i ≤ L / 2 := by
  have hL0 : 0 < L := recursionThreshold_pos.trans_le hL
  have hd : 0 ≤ 2 * d := by have := d_pos; positivity
  have hN : (18 : ℝ) ≤ (recursionExponent : ℝ) * (2 * d) := by
    unfold recursionExponent d
    norm_num
  have hp : (2 : ℝ) ^ (18 : ℕ) ≤ L ^ (2 * d) := by
    calc
      _ = (2 : ℝ) ^ (18 : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((recursionExponent : ℝ) * (2 * d)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hN
      _ = recursionThreshold ^ (2 * d) := by
        unfold recursionThreshold
        exact Real.rpow_natCast_mul (by norm_num) _ _
      _ ≤ L ^ (2 * d) := Real.rpow_le_rpow recursionThreshold_pos.le hL hd
  have he : L ^ (2 * d) * L ^ (1 - 2 * d) = L := by
    rw [← Real.rpow_add hL0]
    simp only [show 2 * d + (1 - 2 * d) = (1 : ℝ) by ring, Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le (1 - 2 * d))
  rw [he] at hm
  have hi : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ (17 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hs := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hL0.le (1 - 2 * d))
  unfold exchangedLevel
  norm_num only [show (2 : ℝ) ^ (18 : ℕ) = 2 * (2 : ℝ) ^ (17 : ℕ) by norm_num] at hm
  linarith

theorem ceil_rank_decreases {L L' : ℝ} (hL : 2 ≤ L) (hLp : 0 ≤ L')
    (hshrink : L' ≤ L / 2) : ⌈L'⌉₊ < ⌈L⌉₊ := by
  have hceil := Nat.ceil_lt_add_one hLp
  have hbound : L' + 1 ≤ L := by linarith
  have hh : (⌈L'⌉₊ : ℝ) < (⌈L⌉₊ : ℝ) := hceil.trans_le (hbound.trans (Nat.le_ceil L))
  exact_mod_cast hh

theorem recursion_ratio_identity {L L' P : ℝ} (hL : 0 < L) (hLp : 0 < L') (hP : 0 < P) :
    (recursionWeight L P / recursionWeight L' P) ^ (1 / 2 : ℝ) * L' ^ (1 + 4 * d) =
      L ^ (1 + 4 * d) * (L' / L) ^ (5 * d) := by
  have hq : recursionWeight L P / recursionWeight L' P = (L / L') ^ (2 - 2 * d) := by
    unfold recursionWeight
    rw [Real.div_rpow hL.le hLp.le]
    field_simp
  rw [hq, ← Real.rpow_mul (div_nonneg hL.le hLp.le),
    show (2 - 2 * d) * (1 / 2) = 1 - d by ring,
    Real.div_rpow hL.le hLp.le, Real.div_rpow hLp.le hL.le]
  have heL : L ^ (1 + 4 * d) = L ^ (1 - d) * L ^ (5 * d) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have heLp : L' ^ (1 + 4 * d) = L' ^ (1 - d) * L' ^ (5 * d) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  rw [heL, heLp]
  field_simp

end
end Erdos287.ClassicalDI.IntervalMean
