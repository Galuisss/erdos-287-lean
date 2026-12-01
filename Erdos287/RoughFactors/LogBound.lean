import Erdos287.RoughFactors.OneBound
import Erdos287.RoughFactors.LogSummation

/-! Actual logarithm-character sums on rough integers via finite summation by parts. -/

noncomputable section

open Complex Real Finset

namespace Erdos287.RoughFactors

open Erdos287.RoughMoebius

lemma tailExponent_nonneg {w : ℝ} (hw : Real.exp 2 ≤ w) : 0 ≤ 1 - 1 / (2 * Real.log w) := by
  have hlw := log_cutoff_ge_two hw
  have hα := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlw
  have heq : 1 / (2 * Real.log w) = (1 / Real.log w) / 2 := by ring
  rw [heq]
  linarith

lemma tailExponent_le_one {w : ℝ} (hw : Real.exp 2 ≤ w) : 1 - 1 / (2 * Real.log w) ≤ 1 := by
  have hlw := log_cutoff_ge_two hw
  have hpos : 0 < 2 * Real.log w := by linarith
  have h := one_div_pos.mpr hpos
  linarith

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def roughLogSum (P : Finset ℕ) (T : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊T⌋₊, Real.log n • roughOneTwist χ P n

/-- A raw logarithmic factor bound valid before the small-conductor restriction is imposed. -/
lemma roughLogSum_raw_bound (hχ : χ ≠ 1) {T w : ℝ} {r : ℕ}
    (hT : 1 ≤ T) (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖roughLogSum χ (forbiddenPrimes w r) T‖ ≤
      (2 * Real.log T) * loss w r * ((q : ℝ) * Real.sqrt T + T ^ (1 - 1 / (2 * Real.log w))) := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  let B : ℝ := loss w r * ((q : ℝ) * Real.sqrt T + T ^ (1 - 1 / (2 * Real.log w)))
  have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (loss_nonneg _ _) (by positivity)
  have hN : 1 ≤ ⌊T⌋₊ := (Nat.le_floor_iff hTpos.le).mpr (by simpa using hT)
  have ha0 : roughOneTwist χ (forbiddenPrimes w r) 0 = 0 := by simp [roughOneTwist]
  have hpoint : ∀ M ≤ ⌊T⌋₊,
      ‖naturalPartialSum (roughOneTwist χ (forbiddenPrimes w r)) M‖ ≤ B := by
    intro M hMN
    by_cases hM0 : M = 0
    · simpa [hM0, naturalPartialSum] using hB
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
    have hMT : (M : ℝ) ≤ T := by
      have hMR : (M : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hMN
      exact hMR.trans (Nat.floor_le hTpos.le)
    have heq : naturalPartialSum (roughOneTwist χ (forbiddenPrimes w r)) M =
        roughOneSum χ (forbiddenPrimes w r) (M : ℝ) := by simp [naturalPartialSum, roughOneSum]
    rw [heq]
    apply (roughOneSum_raw_bound χ hχ hMpos hw hr).trans
    apply mul_le_mul_of_nonneg_left _ (loss_nonneg _ _)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMT) q.cast_nonneg)
      (Real.rpow_le_rpow M.cast_nonneg hMT (tailExponent_nonneg hw))
  have hb := norm_log_sum_le ha0 hN hpoint
  have hlogN : Real.log (⌊T⌋₊ : ℝ) ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hN) (Nat.floor_le hTpos.le)
  calc
    _ ≤ 2 * B * Real.log (⌊T⌋₊ : ℝ) := hb
    _ ≤ 2 * B * Real.log T := mul_le_mul_of_nonneg_left hlogN (by positivity)
    _ = _ := by dsimp [B]; ring

/-- The logarithm factor costs at most `2 log T` beyond the common rough-factor envelope. -/
lemma roughLogSum_bound (hχ : χ ≠ 1) {T w : ℝ} {r : ℕ}
    (hT : 1 ≤ T) (hq : (q : ℝ) ≤ T ^ (1 / 2000000 : ℝ))
    (hw : Real.exp 2 ≤ w) (hr : 1 ≤ r) :
    ‖roughLogSum χ (forbiddenPrimes w r) T‖ ≤
      (2 * Real.log T) * loss w r *
        (2000 * T ^ (1 - 1 / 200000 : ℝ) + T ^ (1 - 1 / (2 * Real.log w))) := by
  apply (roughLogSum_raw_bound χ hχ hT hw hr).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg hT)) (loss_nonneg _ _))
  exact add_le_add (modulus_sqrt_le hT hq) le_rfl

end Erdos287.RoughFactors
