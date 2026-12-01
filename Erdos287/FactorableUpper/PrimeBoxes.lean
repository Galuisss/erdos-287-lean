import Erdos287.FactorableUpper.DirichletProducts

/-! Concrete prime-box components and their divisor-bounded well-factorability. -/

namespace Erdos287.FactorableUpper

noncomputable section

def DivisorWellFactorable (j : ℕ) (D : ℝ) (w : ArithmeticFunction ℂ) : Prop :=
  ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → X * Y = D →
    ∃ f g : ArithmeticFunction ℂ, w = f * g ∧
      (∀ n, f n ≠ 0 → (n : ℝ) ≤ X) ∧ (∀ n, g n ≠ 0 → (n : ℝ) ≤ Y) ∧
      (∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ j) ∧
      (∀ n, ‖g n‖ ≤ (n.divisors.card : ℝ) ^ j)

theorem boxWeight_wellFactorable (bs : List BoxFactor) (D : ℝ)
    (hbudget : capacityBudget D 1 (bs.map BoxFactor.bound)) :
    DivisorWellFactorable bs.length D (boxWeight bs) := by
  intro X Y hX hY hXY
  exact boxWeight_factorization bs hX hY (by rwa [hXY])

def primeBoxFactor (L U : ℕ) (hU : 1 ≤ U) (phase : ℕ → ℂ)
    (hphase : ∀ n, ‖phase n‖ ≤ 1) : BoxFactor where
  coeff := ⟨fun n => if n.Prime ∧ L ≤ n ∧ n ≤ U then phase n else 0,
    by simp [Nat.not_prime_zero]⟩
  bound := U
  one_le_bound := by exact_mod_cast hU
  norm_le_one := by
    intro n
    change ‖if n.Prime ∧ L ≤ n ∧ n ≤ U then phase n else 0‖ ≤ 1
    split_ifs
    · exact hphase n
    · norm_num
  support_bound := by
    intro n hn
    change (if n.Prime ∧ L ≤ n ∧ n ≤ U then phase n else 0) ≠ 0 at hn
    split_ifs at hn with h
    · exact_mod_cast h.2.2
    · contradiction

theorem primeBoxFactor_apply (L U : ℕ) (hU : 1 ≤ U) (phase : ℕ → ℂ)
    (hphase : ∀ n, ‖phase n‖ ≤ 1) (n : ℕ) :
    (primeBoxFactor L U hU phase hphase).coeff n =
      if n.Prime ∧ L ≤ n ∧ n ≤ U then phase n else 0 := rfl

end

end Erdos287.FactorableUpper
