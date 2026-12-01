import Erdos287.ClassicalDI.SharedShort.HB.Dyadic.Active

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Restrict the original WF short carrier to the actual support before the first Cauchy. -/
theorem actualWFRow_short_filter {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C U T V : Finset ℕ) (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ) :
    actualWFRow A e N hN P f g C U T V alpha beta =
      actualWFRow A e N hN P f g (C.filter (fun s => g s ≠ 0)) U T V alpha beta := by
  unfold actualWFRow
  rw [sum_filter]
  apply sum_congr rfl
  intro s hs
  by_cases hgs : g s = 0
  · simp only [hgs, ne_eq, not_true_eq_false, ite_false, squarefreeArithmeticFactor_apply,
      ite_self, zero_mul]
  · simp only [hgs, ne_eq, not_false_eq_true, ite_true]

theorem actualWFRow_short_extend {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (f g : ArithmeticFunction ℂ) (C C' U T V : Finset ℕ) (alpha : ℕ → ℂ) (beta : ℕ → ℕ → ℂ)
    (hCC : C ⊆ C') (hzero : ∀ s ∈ C', s ∉ C → g s = 0) :
    actualWFRow A e N hN P f g C U T V alpha beta =
      actualWFRow A e N hN P f g C' U T V alpha beta := by
  unfold actualWFRow
  apply sum_subset hCC
  intro s hs hn
  simp only [squarefreeArithmeticFactor_apply, hzero s hs hn, ite_self, zero_mul]

theorem dyadicSlice_Icc_full (B c : ℕ) (hB : 2 ^ (c + 1) ≤ B + 1) :
    dyadicSlice (Icc 1 B) c = Ico (2 ^ c) (2 ^ (c + 1)) := by
  apply subset_antisymm (dyadicSlice_subset_interval (fun s hs => (mem_Icc.mp hs).1) c)
  intro s hs
  have hh := mem_Ico.mp hs
  have hs0 : 0 < s := (Nat.two_pow_pos c).trans_le hh.1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hs0, by omega⟩,
    Nat.log_eq_of_pow_le_of_lt_pow hh.1 hh.2⟩

theorem squarefree_outer_mass_short_filter (g : ArithmeticFunction ℂ) (C : Finset ℕ) :
    (∑ s ∈ C, ‖squarefreeArithmeticFactor g s‖ ^ 2) =
      ∑ s ∈ C.filter (fun s => g s ≠ 0), ‖squarefreeArithmeticFactor g s‖ ^ 2 := by
  rw [sum_filter]
  apply sum_congr rfl
  intro s hs
  by_cases hgs : g s = 0
  · simp only [hgs, ne_eq, not_true_eq_false, ite_false, squarefreeArithmeticFactor_apply,
      ite_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · simp only [hgs, ne_eq, not_false_eq_true, ite_true]

theorem short_filter_dyadic_support (g : ArithmeticFunction ℂ) (B c : ℕ) :
    (dyadicSlice (Icc 1 B) c).filter (fun s => g s ≠ 0) ⊆ Ico (2 ^ c) (2 * 2 ^ c) := by
  intro s hs
  have hh := dyadicSlice_subset_interval (fun v hv => (mem_Icc.mp hv).1) c (mem_filter.mp hs).1
  simpa only [pow_succ, mul_comm] using hh

end
end Erdos287.ClassicalDI.SharedShort.HB
