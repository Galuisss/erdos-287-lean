import Erdos287.TypeIIDeletions.Domain
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos287.TypeIIDeletions

open scoped Classical

noncomputable def omega (d : ℕ) : ℕ := d.primeFactors.card

theorem two_pow_omega_le_divisors (d : ℕ) (hd : d ≠ 0) : 2 ^ omega d ≤ d.divisors.card := by
  rw [Nat.card_divisors hd]
  calc
    _ = ∏ _p ∈ d.primeFactors, 2 := by simp [omega]
    _ ≤ _ := Finset.prod_le_prod (fun p hp => by
      have hh := Nat.mem_primeFactors.mp hp
      have ht := hh.1.factorization_pos_of_dvd hd hh.2.1
      omega)

theorem exp_omega_le_divisor_sq (d : ℕ) (hd : d ≠ 0) :
    Real.exp (omega d : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 := by
  calc
    _ = Real.exp 1 ^ omega d := (Real.exp_one_pow _).symm
    _ ≤ (4 : ℝ) ^ omega d := pow_le_pow_left₀ (Real.exp_nonneg _)
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = ((2 : ℝ) ^ omega d) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast two_pow_omega_le_divisors d hd) _

noncomputable def squarefreeDivisors (N : ℕ) : Finset ℕ := N.divisors.filter Squarefree

noncomputable def largeOmegaDivisors (N : ℕ) (T : ℝ) : Finset ℕ :=
  (squarefreeDivisors N).filter fun d => T < (omega d : ℝ)

theorem divisor_coefficient_sum (N J : ℕ) (c : ℕ → ℂ)
    (hc : ∀ d ∈ squarefreeDivisors N, ‖c d‖ ≤ (d.divisors.card : ℝ) ^ J) :
    (∑ d ∈ squarefreeDivisors N, ‖c d‖) ≤ (N.divisors.card : ℝ) ^ (J + 1) := by
  by_cases hN : N = 0
  · simp [hN, squarefreeDivisors]
  have hmono (d : ℕ) (hd : d ∈ squarefreeDivisors N) :
      (d.divisors.card : ℝ) ≤ N.divisors.card := by
    exact_mod_cast ProgressionDivisors.divisor_card_le_of_dvd hN
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  calc
    _ ≤ ∑ _d ∈ squarefreeDivisors N, (N.divisors.card : ℝ) ^ J :=
      Finset.sum_le_sum (fun d hd => (hc d hd).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hmono d hd) _))
    _ = ((squarefreeDivisors N).card : ℝ) * (N.divisors.card : ℝ) ^ J := by simp
    _ ≤ (N.divisors.card : ℝ) * (N.divisors.card : ℝ) ^ J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le N.divisors Squarefree)
        (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [pow_succ]; ring

theorem large_omega_coefficient_sum (N J : ℕ) (T : ℝ) (c : ℕ → ℂ)
    (hc : ∀ d ∈ squarefreeDivisors N, ‖c d‖ ≤ (d.divisors.card : ℝ) ^ J) :
    (∑ d ∈ largeOmegaDivisors N T, ‖c d‖) ≤
      Real.exp (-T) * (N.divisors.card : ℝ) ^ (J + 3) := by
  by_cases hN : N = 0
  · simp [hN, largeOmegaDivisors, squarefreeDivisors]
  have hmono (d : ℕ) (hd : d ∈ largeOmegaDivisors N T) :
      (d.divisors.card : ℝ) ≤ N.divisors.card := by
    exact_mod_cast ProgressionDivisors.divisor_card_le_of_dvd hN
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
  have hpoint (d : ℕ) (hd : d ∈ largeOmegaDivisors N T) :
      ‖c d‖ ≤ Real.exp (-T) * (d.divisors.card : ℝ) ^ (J + 2) := by
    have hs := (Finset.mem_filter.mp hd).1
    have hT := (Finset.mem_filter.mp hd).2
    have hd0 : d ≠ 0 := by
      intro hd0
      have hh := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
      rw [hd0, zero_dvd_iff] at hh
      exact hN hh
    have he : Real.exp T ≤ (d.divisors.card : ℝ) ^ 2 :=
      (Real.exp_le_exp.mpr hT.le).trans (exp_omega_le_divisor_sq d hd0)
    calc
      _ = Real.exp (-T) * (Real.exp T * ‖c d‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-T) * ((d.divisors.card : ℝ) ^ 2 * (d.divisors.card : ℝ) ^ J) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he (hc d hs) (norm_nonneg _) (by positivity))
          (Real.exp_nonneg _)
      _ = _ := by rw [← pow_add, Nat.add_comm 2 J]
  calc
    _ ≤ ∑ _d ∈ largeOmegaDivisors N T, Real.exp (-T) * (N.divisors.card : ℝ) ^ (J + 2) :=
      Finset.sum_le_sum (fun d hd => (hpoint d hd).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hmono d hd) _)
          (Real.exp_nonneg _)))
    _ = ((largeOmegaDivisors N T).card : ℝ) *
        (Real.exp (-T) * (N.divisors.card : ℝ) ^ (J + 2)) := by simp
    _ ≤ (N.divisors.card : ℝ) * (Real.exp (-T) * (N.divisors.card : ℝ) ^ (J + 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    _ = _ := by rw [show J + 3 = (J + 2) + 1 by omega, pow_succ]; ring

end Erdos287.TypeIIDeletions
