import Erdos287.ClassicalDI.Threshold.LegacyPayments
import Erdos287.ClassicalDI.IntervalMean.Constants
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.ClassicalDI.SharedShort
noncomputable section
open PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

def firstCompletionModulus (x : ℝ) : ℕ := 2 * ⌊x ^ (3 : ℕ)⌋₊ + 1

instance firstCompletionModulus_neZero (x : ℝ) : NeZero (firstCompletionModulus x) :=
  ⟨by unfold firstCompletionModulus; omega⟩

theorem lt_firstCompletionModulus {x : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ x ^ (3 : ℕ)) :
    n < firstCompletionModulus x := by
  have hh := Nat.le_floor hn
  unfold firstCompletionModulus
  omega

/-- The finite interval Fourier expansion has a concrete modulus and paid logarithmic norm. -/
theorem firstCompletionModulus_log_M0 {x : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    3 + 2 * Real.log (firstCompletionModulus x) ≤ x ^ IntervalMean.v := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hxL := Threshold.one_le_log_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hq0 : (0 : ℝ) < firstCompletionModulus x := by
    exact_mod_cast (NeZero.pos (firstCompletionModulus x))
  have hq : (firstCompletionModulus x : ℝ) ≤ 3 * x ^ (3 : ℕ) := by
    have hf := Nat.floor_le (pow_nonneg hx0.le 3)
    have hh : 1 ≤ x ^ (3 : ℕ) := one_le_pow₀ hx1
    simp only [firstCompletionModulus, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hlog : Real.log (firstCompletionModulus x) ≤ 3 + 3 * Real.log x := by
    apply (Real.log_le_log hq0 hq).trans
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 3 hx0.ne'), Real.log_pow]
    have hh : Real.log (3 : ℝ) ≤ 3 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3)
    norm_num
    linarith
  have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (J := 1) (by norm_num)
  rw [pow_one] at hp
  exact (show 3 + 2 * Real.log (firstCompletionModulus x) ≤ 100 * Real.log x by linarith).trans hp

end
end Erdos287.ClassicalDI.SharedShort
