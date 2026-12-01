import Erdos287.HeathBrown.Factors
import Mathlib.Basic.Complex.Basic

/-! The fourth-order Heath–Brown identity against an arbitrary complex finite test weight. -/

noncomputable section

open Finset
open scoped BigOperators

namespace Erdos287.HeathBrown

/-- The finite factor sum tested against a complex weight. -/
def weightedFactorSum (U j : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ s, (factorSum U j n : ℂ) * w n

/-- The exact decomposition used before dyadic splitting and Type I/II estimates. -/
theorem weighted_identity (U : ℕ) (s : Finset ℕ) (w : ℕ → ℂ)
    (hs : ∀ n ∈ s, n ≤ U ^ 4) :
    (∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * w n) =
      4 * weightedFactorSum U 1 s w - 6 * weightedFactorSum U 2 s w +
        4 * weightedFactorSum U 3 s w - weightedFactorSum U 4 s w := by
  calc
    _ = ∑ n ∈ s,
        (4 * ((factorSum U 1 n : ℂ) * w n) -
          6 * ((factorSum U 2 n : ℂ) * w n) +
          4 * ((factorSum U 3 n : ℂ) * w n) - (factorSum U 4 n : ℂ) * w n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [identity_factorSum (hs n hn)]
      push_cast
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl

end Erdos287.HeathBrown
