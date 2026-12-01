import Erdos287.Problem

namespace Erdos287

theorem statementFrom_mono {A B : ℕ} (hAB : A ≤ B)
    (hA : StatementFrom A) : StatementFrom B := by
  intro k hk s hm hs hsum hM
  exact hA k hk s hm hs hsum (hAB.trans hM)

theorem originalStatement_implies_tailStatement
    (h : OriginalStatement) : TailStatement := by
  intro k hk s hm hs hsum _
  exact h k hk s hm hs hsum

theorem tailStatement_implies_eventuallyStatement
    (h : TailStatement) : EventuallyStatement :=
  ⟨M26, h⟩

/-- Exact arithmetic bridge for the modular obstruction arguments. -/
theorem sum_reciprocals_rat_iff_real {k : ℕ} (s : Fin k → ℕ) :
    (∑ i : Fin k, 1 / (s i : ℚ) = 1) ↔
      (∑ i : Fin k, 1 / (s i : ℝ) = 1) := by
  constructor
  · intro h
    have hc := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hc
  · intro h
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h

theorem max_gap_le_iff {k d : ℕ} (s : Fin k → ℕ) :
    max_gap k s ≤ d ↔
      ∀ i : Fin (k - 1),
        s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩ ≤ d := by
  simp [max_gap]

end Erdos287
