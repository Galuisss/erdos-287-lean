/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The definition of max_gap and the problem statement are adapted from
FormalConjectures/ErdosProblems/287.lean at d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af.
-/
import Erdos287.Threshold

namespace Erdos287

/-- Maximum gap between consecutive terms, with the upstream definition. -/
def max_gap (k : ℕ) (s : Fin k → ℕ) : ℕ :=
  Finset.sup Finset.univ (fun i : Fin (k - 1) =>
    s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)

/-- The original Erdős 287 statement in Formal Conjectures. -/
def OriginalStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    3 ≤ max_gap k s

/-- The upstream statement with a lower bound on the largest denominator. -/
def StatementFrom (M₀ : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    M₀ ≤ s ⟨k - 1, by omega⟩ →
    3 ≤ max_gap k s

/-- Project goal: Erdős 287 for every largest denominator at least `M26`. -/
def TailStatement : Prop := StatementFrom M26

/-- Qualitative sufficiently-large version, measured by the largest denominator. -/
def EventuallyStatement : Prop := ∃ M₀ : ℕ, StatementFrom M₀

end Erdos287
