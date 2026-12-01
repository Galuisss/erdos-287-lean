import Mathlib.Algebra.BigOperators.Module
import Erdos287.RoughMoebius

/-! Genuine finite summation by parts for logarithm-weighted coefficient sums. -/

noncomputable section

open Complex Real Finset

namespace Erdos287.RoughFactors

def naturalPartialSum (a : ℕ → ℂ) (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, a n

/-- A uniform bound on actual finite partial sums controls their logarithmic weight. -/
theorem norm_log_sum_le {a : ℕ → ℂ} {N : ℕ} {B : ℝ} (ha0 : a 0 = 0) (hN : 1 ≤ N)
    (hbound : ∀ M ≤ N, ‖naturalPartialSum a M‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, Real.log n • a n‖ ≤ 2 * B * Real.log N := by
  have hB : 0 ≤ B := by simpa [naturalPartialSum] using hbound 0 (Nat.zero_le N)
  have hG (M : ℕ) : (∑ n ∈ range (M + 1), a n) = naturalPartialSum a M := by
    rw [sum_range_succ', ha0, add_zero]
    unfold naturalPartialSum
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hid := sum_Ico_by_parts (fun n : ℕ ↦ Real.log n) a (m := 1) (n := N + 1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_one, Real.log_one, zero_smul, sub_zero] at hid
  simp_rw [hG] at hid
  rw [Ico_add_one_right_eq_Icc] at hid
  have hdiff (k : ℕ) (hk : k ∈ Ico 1 N) : 0 ≤ Real.log (k + 1 : ℕ) - Real.log k := by
    apply sub_nonneg.mpr
    apply Real.log_le_log
    · exact_mod_cast (zero_lt_one.trans_le (mem_Ico.mp hk).1)
    · exact_mod_cast Nat.le_succ k
  have htail : ‖∑ k ∈ Ico 1 N, (Real.log (k + 1 : ℕ) - Real.log k) • naturalPartialSum a k‖ ≤
      B * Real.log N := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ Ico 1 N, (Real.log (k + 1 : ℕ) - Real.log k) * B := by
        apply sum_le_sum
        intro k hk
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdiff k hk)]
        exact mul_le_mul_of_nonneg_left (hbound k (Nat.le_of_lt (mem_Ico.mp hk).2)) (hdiff k hk)
      _ = B * Real.log N := by
        rw [← sum_mul, sum_Ico_sub (fun k : ℕ ↦ Real.log k) hN]
        simp [mul_comm]
  rw [hid]
  calc
    _ ≤ ‖Real.log N • naturalPartialSum a N‖ +
        ‖∑ k ∈ Ico 1 N, (Real.log (k + 1 : ℕ) - Real.log k) • naturalPartialSum a k‖ := norm_sub_le _ _
    _ ≤ Real.log N * B + B * Real.log N := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg N)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbound N le_rfl) (Real.log_natCast_nonneg N)) htail
    _ = _ := by ring

end Erdos287.RoughFactors
