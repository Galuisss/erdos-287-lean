import Erdos287.FactorableUpper.CodedDetection
import Erdos287.FactorableUpper.PrimeBoxes
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A disjoint finite dyadic cover with the explicit box-count budget. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset
open scoped Classical

attribute [local irreducible] sieveDimension M26

def dyadicIndex (n : ℕ) : ℕ := Nat.log 2 n
def dyadicCount (N : ℝ) : ℕ := Nat.log 2 ⌊N⌋₊ + 1
def dyadicUpper (j : ℕ) : ℕ := 2 ^ (j + 1)

theorem dyadicUpper_le_two_mul {n : ℕ} (hn : n ≠ 0) : dyadicUpper (dyadicIndex n) ≤ 2 * n := by
  have h := Nat.pow_log_le_self 2 hn
  simpa only [dyadicUpper, dyadicIndex, pow_succ, mul_comm] using Nat.mul_le_mul_left 2 h

theorem lt_dyadicUpper (n : ℕ) : n < dyadicUpper (dyadicIndex n) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

theorem dyadicIndex_lt_count {n : ℕ} {N : ℝ} (hnN : (n : ℝ) ≤ N) :
    dyadicIndex n < dyadicCount N := by
  have hnf : n ≤ ⌊N⌋₊ := Nat.le_floor hnN
  exact Nat.lt_succ_of_le (Nat.log_mono_right hnf)

theorem dyadicCount_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (dyadicCount N : ℝ) ≤ 2 * Real.log N := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans (encoding_scale_large_M26 hN)
  have hf1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN1)
  have hf0 : ⌊N⌋₊ ≠ 0 := by omega
  have hpow : (2 : ℝ) ^ Nat.log 2 ⌊N⌋₊ ≤ N := by
    exact (show (2 : ℝ) ^ Nat.log 2 ⌊N⌋₊ ≤ (⌊N⌋₊ : ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 hf0).trans (Nat.floor_le hN0.le)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 ⌊N⌋₊) hpow
  rw [Real.log_pow] at hl
  have h2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 ⌊N⌋₊))
  have hv := two_pow_le_log_of_M26_quarter_le (e := 2)
    (by have := threshold_exponent_ge_1024; omega) hN
  simp only [dyadicCount, Nat.cast_add, Nat.cast_one]
  norm_num at hv
  linarith

def dyadicPrimeFactor (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ℕ)
    (phase : ℕ → ℂ) (hphase : ∀ n, ‖phase n‖ ≤ 1) : BoxFactor where
  coeff := ⟨fun n => if n ∈ P ∧ dyadicIndex n = j then phase n else 0,
    by simp [(show 0 ∉ P from fun h => Nat.not_prime_zero (hP 0 h))]⟩
  bound := dyadicUpper j
  one_le_bound := by
    exact_mod_cast (show 1 ≤ dyadicUpper j from one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)))
  norm_le_one := by
    intro n
    change ‖if n ∈ P ∧ dyadicIndex n = j then phase n else 0‖ ≤ 1
    split_ifs
    · exact hphase n
    · norm_num
  support_bound := by
    intro n hn
    change (if n ∈ P ∧ dyadicIndex n = j then phase n else 0) ≠ 0 at hn
    split_ifs at hn with h
    · exact_mod_cast (show n ≤ dyadicUpper j by rw [← h.2]; exact (lt_dyadicUpper n).le)
    · contradiction

theorem dyadicPrimeFactor_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {p j : ℕ} (hp : p ∈ P) (hj : dyadicIndex p = j)
    (phase : ℕ → ℂ) (hphase : ∀ n, ‖phase n‖ ≤ 1) :
    (dyadicPrimeFactor P hP j phase hphase).bound ≤ 2 * (p : ℝ) := by
  change (dyadicUpper j : ℝ) ≤ 2 * (p : ℝ)
  rw [← hj]
  exact_mod_cast dyadicUpper_le_two_mul (hP p hp).ne_zero

theorem dyadicPrimeFactor_apply (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ℕ)
    (phase : ℕ → ℂ) (hphase : ∀ n, ‖phase n‖ ≤ 1) (n : ℕ) :
    (dyadicPrimeFactor P hP j phase hphase).coeff n =
      if n ∈ P ∧ dyadicIndex n = j then phase n else 0 := rfl

end

end Erdos287.FactorableUpper
