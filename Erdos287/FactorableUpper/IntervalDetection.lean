import Erdos287.FactorableUpper.IntervalFourier

/-! The finite Fourier intervals detect unwrapped support and signed order exactly. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset

variable {q : ℕ} [NeZero q]

theorem intervalCount_eq_ite (A L : ℕ) (hAL : A + L ≤ q) (x : ZMod q) :
    intervalCount q (A : ℤ) L x = if A ≤ x.val ∧ x.val < A + L then 1 else 0 := by
  have hpoint (j : ℕ) (hj : j < L) : (((A : ℤ) : ZMod q) + (j : ZMod q)).val = A + j := by
    rw [Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : A + j < q)]
  by_cases hx : A ≤ x.val ∧ x.val < A + L
  · let j := x.val - A
    have hj : j < L := by dsimp [j]; omega
    have haj : A + j = x.val := by dsimp [j]; omega
    have hxeq : x = ((A : ℤ) : ZMod q) + (j : ZMod q) := by
      rw [Int.cast_natCast, ← Nat.cast_add, haj, ZMod.natCast_zmod_val]
    rw [if_pos hx, intervalCount]
    calc
      (∑ k ∈ range L, if x = ((A : ℤ) : ZMod q) + (k : ZMod q) then (1 : ℂ) else 0) =
          if x = ((A : ℤ) : ZMod q) + (j : ZMod q) then 1 else 0 := by
        apply sum_eq_single j
        · intro k hk hkj
          have hnot : ¬x = ((A : ℤ) : ZMod q) + (k : ZMod q) := by
            intro heq
            have hval : x.val = A + k := (congrArg ZMod.val heq).trans (hpoint k (mem_range.mp hk))
            omega
          exact if_neg hnot
        · intro hnot
          exact (hnot (mem_range.mpr hj)).elim
      _ = 1 := if_pos hxeq
  · rw [if_neg hx, intervalCount]
    apply sum_eq_zero
    intro j hj
    have hnot : ¬x = ((A : ℤ) : ZMod q) + (j : ZMod q) := by
      intro heq
      have hval : x.val = A + j := (congrArg ZMod.val heq).trans (hpoint j (mem_range.mp hj))
      exact hx ⟨by omega, by have := mem_range.mp hj; omega⟩
    exact if_neg hnot

theorem intervalCount_nat_le {H n : ℕ} (hH : H < q) (hn : n < q) :
    intervalCount q 0 (H + 1) (n : ZMod q) = if n ≤ H then 1 else 0 := by
  have h := intervalCount_eq_ite (q := q) 0 (H + 1) (by omega) (n : ZMod q)
  simpa only [Nat.cast_zero, zero_add, ZMod.val_natCast_of_lt hn, zero_le, true_and,
    Nat.lt_add_one_iff] using h

theorem intervalCount_difference {a b : ℕ} (hmargin : 4 * (a + b + 1) ≤ q) :
    intervalCount q 1 (q / 2) ((a : ZMod q) - (b : ZMod q)) = if b < a then 1 else 0 := by
  have hq : 4 ≤ q := by omega
  have h := intervalCount_eq_ite (q := q) 1 (q / 2) (by omega) ((a : ZMod q) - (b : ZMod q))
  simp only [Nat.cast_one] at h
  rw [h]
  by_cases hba : b < a
  · have hbal : b ≤ a := hba.le
    have heq : (a : ZMod q) - (b : ZMod q) = ((a - b : ℕ) : ZMod q) := by rw [Nat.cast_sub hbal]
    rw [heq, ZMod.val_natCast_of_lt (by omega : a - b < q)]
    simp only [if_pos hba]
    exact if_pos ⟨by omega, by omega⟩
  · by_cases hab : a = b
    · subst b
      simp
    · have hab' : a < b := by omega
      have heq : (a : ZMod q) - (b : ZMod q) = ((q - (b - a) : ℕ) : ZMod q) := by
        rw [Nat.cast_sub (by omega : b - a ≤ q), ZMod.natCast_self, Nat.cast_sub hab'.le]
        ring
      rw [heq, ZMod.val_natCast_of_lt (by omega : q - (b - a) < q)]
      simp only [if_neg hba]
      exact if_neg (by omega)

end

end Erdos287.FactorableUpper
