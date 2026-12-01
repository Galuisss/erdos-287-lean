import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

/-- Coefficients of the exact expansion into initial intervals. -/
def prefixAtom (w : ℕ → ℂ) (N k : ℕ) : ℂ := if k = N then w N else w k - w (k + 1)

theorem prefixAtom_tail (w : ℕ → ℂ) {n N : ℕ} (hn : n ≤ N) :
    (∑ k ∈ Icc n N, prefixAtom w N k) = w n := by
  classical
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hn]
  have he : (∑ k ∈ Ico n N, prefixAtom w N k) = ∑ k ∈ Ico n N, (w k - w (k + 1)) := by
    apply sum_congr rfl
    intro k hk
    exact ite_eq_right (ne_of_lt (mem_Ico.mp hk).2)
  have ht : (∑ k ∈ Ico n N, (w k - w (k + 1))) = w n - w N := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k ↦ -w k) hn
  rw [he, ht, prefixAtom, ite_eq_left rfl]
  abel

theorem prefixAtom_l1 (w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Icc 1 N, ‖prefixAtom w N k‖) =
      ‖w N‖ + ∑ k ∈ Ico 1 N, ‖w (k + 1) - w k‖ := by
  classical
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hN]
  have he : (∑ k ∈ Ico 1 N, ‖prefixAtom w N k‖) = ∑ k ∈ Ico 1 N, ‖w (k + 1) - w k‖ := by
    apply sum_congr rfl
    intro k hk
    rw [prefixAtom, ite_eq_right (ne_of_lt (mem_Ico.mp hk).2), norm_sub_rev]
  rw [he, prefixAtom, ite_eq_left rfl, add_comm]

/-- Finite Abel summation, retaining the literal original prefixes. -/
theorem weighted_sum_eq_prefix_atoms (N : ℕ) (w F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, w n * F n) =
      ∑ k ∈ Icc 1 N, prefixAtom w N k * ∑ n ∈ Icc 1 k, F n := by
  classical
  symm
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
        if n ≤ k then prefixAtom w N k * F n else 0 := by
      apply sum_congr rfl
      intro k hk
      have hkN := (mem_Icc.mp hk).2
      have hI : Icc 1 k = (Icc 1 N).filter (fun n ↦ n ≤ k) := by
        ext n
        simp only [mem_Icc, mem_filter]
        omega
      rw [hI, mul_sum, sum_filter]
    _ = ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
        if n ≤ k then prefixAtom w N k * F n else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hI : (Icc 1 N).filter (fun k ↦ n ≤ k) = Icc n N := by
        ext k
        simp only [mem_filter, mem_Icc]
        omega
      rw [← sum_filter, hI, ← sum_mul, prefixAtom_tail w (mem_Icc.mp hn).2]

theorem weighted_matrix_eq_prefix_atoms (N : ℕ) (w v : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (w m * v n) * F m n) =
      ∑ k ∈ Icc 1 N, ∑ l ∈ Icc 1 N, (prefixAtom w N k * prefixAtom v N l) *
        ∑ m ∈ Icc 1 k, ∑ n ∈ Icc 1 l, F m n := by
  classical
  have hrow : (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (w m * v n) * F m n) =
      ∑ m ∈ Icc 1 N, w m * ∑ n ∈ Icc 1 N, v n * F m n := by
    simp only [mul_sum, mul_assoc]
  calc
    _ = ∑ m ∈ Icc 1 N, w m * ∑ n ∈ Icc 1 N, v n * F m n := hrow
    _ = ∑ k ∈ Icc 1 N, prefixAtom w N k * ∑ m ∈ Icc 1 k, ∑ n ∈ Icc 1 N, v n * F m n :=
      weighted_sum_eq_prefix_atoms N w _
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      have hs : (∑ m ∈ Icc 1 k, ∑ n ∈ Icc 1 N, v n * F m n) =
          ∑ n ∈ Icc 1 N, v n * ∑ m ∈ Icc 1 k, F m n := by
        rw [sum_comm]
        simp only [mul_sum]
      rw [hs, weighted_sum_eq_prefix_atoms N v (fun n ↦ ∑ m ∈ Icc 1 k, F m n), mul_sum]
      apply sum_congr rfl
      intro l hl
      have he : (∑ n ∈ Icc 1 l, ∑ m ∈ Icc 1 k, F m n) =
          ∑ m ∈ Icc 1 k, ∑ n ∈ Icc 1 l, F m n := sum_comm
      rw [he]
      ring

end

end Erdos287.PairPrimeMoment
