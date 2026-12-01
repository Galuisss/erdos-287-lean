import Main

/-! The analytic input supplied by the compact proof of Dirichlet GRH. -/

namespace Erdos287

/-- Nonvanishing input for the explicit estimates in the source argument. -/
theorem LFunction_ne_zero_of_seven_eighths_lt_re
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  exact _root_.LFunction_ne_zero_of_half_lt_re q χ s (by linarith) hpole

end Erdos287
