import Erdos287.RootDistributionReduction.CanonicalPoissonBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

/-- Root labels retain their divisor moment rather than a power-of-N point bound. -/
theorem retainedRootWFWeight_l1_divisor_le {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ)
    (hlam : ∀ d, |lam d| ≤ 1) (f : ArithmeticFunction ℂ) (J : ℕ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (aux r : ℕ) (haux : Squarefree aux) (hcop : aux.Coprime (preSieveModulus U A.modulus)) :
    (∑ a ∈ retainedAuxiliaryRoots A e aux, ‖retainedRootWFWeight A U e lam f aux r hcop a‖) ≤
      (aux.divisors.card : ℝ) ^ (k + 2) * (r.divisors.card : ℝ) ^ J := by
  have hn : n ≤ k := by
    have hh := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hh
    omega
  have hroot := root_count_divisor_power (hn.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))) haux.ne_zero
  have hmass := retainedRootCoefficient_l1 A U e lam aux haux hcop hlam
  have hmass' : (∑ a ∈ retainedAuxiliaryRoots A e aux, |retainedRootCoefficient A U e lam aux a hcop|) ≤
      (aux.divisors.card : ℝ) ^ (k + 2) := by
    apply hmass.trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hroot) (by positivity)
  rw [retainedRootWFWeight_l1]
  exact mul_le_mul hmass' ((squarefreeArithmeticFactor_norm f r).trans (hf r)) (norm_nonneg _) (by positivity)

attribute [local irreducible] sieveDimension M26

theorem actual_retainedRootWFWeight_l1_divisor_le {n : ℕ} (A : IntegerTemplate sieveDimension) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : 1 < N)
    (f : ArithmeticFunction ℂ) (J : ℕ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ J)
    (aux r : ℕ) (haux : Squarefree aux) (hcop : aux.Coprime (preSieveModulus U A.modulus)) :
    (∑ a ∈ retainedAuxiliaryRoots A e aux,
      ‖retainedRootWFWeight A U e (sieveMarkedCoefficients e N hN) f aux r hcop a‖) ≤
        (aux.divisors.card : ℝ) ^ (sieveDimension + 2) * (r.divisors.card : ℝ) ^ J :=
  retainedRootWFWeight_l1_divisor_le A U e (sieveMarkedCoefficients e N hN)
    (abs_sieveMarkedCoefficients_le_one e N hN) f J hf aux r haux hcop

end

end Erdos287.PairPrimeMoment
