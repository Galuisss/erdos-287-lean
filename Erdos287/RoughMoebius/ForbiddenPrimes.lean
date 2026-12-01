import Erdos287.RoughMoebius.Convolution
import Erdos287.RoughMoebius.EulerBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-! The actual excluded primes and the divisor-count cost of the additional modulus. -/

noncomputable section

open ArithmeticFunction Real Finset
open scoped ArithmeticFunction.Moebius

namespace Erdos287.RoughMoebius

def smallPrimes (w : ℝ) : Finset ℕ := Nat.primesBelow (⌊w⌋₊ + 1)

def forbiddenPrimes (w : ℝ) (r : ℕ) : Finset ℕ := smallPrimes w ∪ r.primeFactors

def isRough (w : ℝ) (r n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, w < (p : ℝ) ∧ ¬p ∣ r

instance (w : ℝ) (r n : ℕ) : Decidable (isRough w r n) := by
  unfold isRough
  infer_instance

lemma smallPrimes_prime {w : ℝ} {p : ℕ} (hp : p ∈ smallPrimes w) : p.Prime :=
  (Nat.mem_primesBelow.mp hp).2

lemma smallPrimes_le {w : ℝ} (hw : 0 ≤ w) {p : ℕ} (hp : p ∈ smallPrimes w) : (p : ℝ) ≤ w := by
  have hpn : p ≤ ⌊w⌋₊ := Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1
  have hpReal : (p : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast hpn
  exact hpReal.trans (Nat.floor_le hw)

lemma mem_smallPrimes_iff {w : ℝ} (hw : 0 ≤ w) {p : ℕ} (hp : p.Prime) :
    p ∈ smallPrimes w ↔ (p : ℝ) ≤ w := by
  simp only [smallPrimes, Nat.mem_primesBelow, hp, and_true, Nat.lt_succ_iff]
  exact Nat.le_floor_iff hw

lemma forbiddenPrimes_prime (w : ℝ) (r : ℕ) {p : ℕ} (hp : p ∈ forbiddenPrimes w r) : p.Prime := by
  rcases mem_union.mp hp with hp | hp
  · exact smallPrimes_prime hp
  · exact Nat.prime_of_mem_primeFactors hp

lemma mem_forbiddenPrimes_iff {w : ℝ} (hw : 0 ≤ w) {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime) :
    p ∈ forbiddenPrimes w r ↔ (p : ℝ) ≤ w ∨ p ∣ r := by
  rw [forbiddenPrimes, mem_union, mem_smallPrimes_iff hw hp, Nat.mem_primeFactors]
  simp [hp, hr]

lemma roughIndicator_eq (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    roughIndicator P n = if ∀ p ∈ n.primeFactors, p ∉ P then 1 else 0 := by
  rw [roughIndicator, ArithmeticFunction.prodPrimeFactors_apply hn]
  by_cases hg : ∀ p ∈ n.primeFactors, p ∉ P
  · rw [ite_eq_left hg]
    exact prod_eq_one (fun p hp ↦ ite_eq_right (hg p hp))
  · rw [ite_eq_right hg]
    push Not at hg
    obtain ⟨p, hp, hpP⟩ := hg
    exact prod_eq_zero hp (ite_eq_left hpP)

lemma roughIndicator_forbidden {w : ℝ} (hw : 0 ≤ w) {r n : ℕ} (hr : r ≠ 0) (hn : n ≠ 0) :
    roughIndicator (forbiddenPrimes w r) n = if isRough w r n then 1 else 0 := by
  rw [roughIndicator_eq _ hn]
  congr 1
  apply propext
  unfold isRough
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [mem_forbiddenPrimes_iff hw hr (Nat.prime_of_mem_primeFactors hp), not_or, not_le]

lemma two_pow_primeFactors_card_le {r : ℕ} (hr : r ≠ 0) :
    (2 : ℕ) ^ r.primeFactors.card ≤ r.divisors.card := by
  rw [Nat.card_divisors hr]
  calc (2 : ℕ) ^ r.primeFactors.card = ∏ _p ∈ r.primeFactors, (2 : ℕ) := by simp
       _ ≤ ∏ p ∈ r.primeFactors, (r.factorization p + 1) := by
         apply prod_le_prod
         intro p hp
         have hmem := Nat.mem_primeFactors.mp hp
         have hpos := hmem.1.factorization_pos_of_dvd hr hmem.2.1
         omega

lemma primeFactors_primeProduct_bound {r : ℕ} (hr : r ≠ 0) {σ : ℝ} (hσ : (1 / 2 : ℝ) ≤ σ) :
    primeProduct r.primeFactors σ ≤ (r.divisors.card : ℝ) ^ 2 := by
  rw [primeProduct, filter_true_of_mem (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)]
  calc
    _ ≤ ∏ _p ∈ r.primeFactors, (4 : ℝ) := prod_le_prod₀
      (fun p hp ↦ (primeFactor_pos (by linarith) (Nat.prime_of_mem_primeFactors hp)).le)
      (fun p hp ↦ primeFactor_le_four hσ (Nat.prime_of_mem_primeFactors hp))
    _ = (4 : ℝ) ^ r.primeFactors.card := by simp
    _ ≤ (r.divisors.card : ℝ) ^ 2 := by
      have heq : ((2 : ℝ) ^ r.primeFactors.card) ^ 2 = (4 : ℝ) ^ r.primeFactors.card := by
        rw [pow_two, ← mul_pow]
        norm_num
      rw [← heq]
      have hpow : (2 : ℝ) ^ r.primeFactors.card ≤ r.divisors.card := by
        exact_mod_cast two_pow_primeFactors_card_le hr
      exact pow_le_pow_left₀ (by positivity) hpow 2

/-- This is exactly the finite Möbius sum excluding all primes at most `w` and all primes dividing `r`. -/
lemma roughSum_forbidden_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {w T : ℝ} {r : ℕ}
    (hw : 0 ≤ w) (hr : r ≠ 0) :
    roughSum (forbiddenPrimes w r) χ T =
      ∑ n ∈ Icc 1 ⌊T⌋₊ with isRough w r n, χ n * (μ n : ℂ) := by
  rw [roughSum, sum_filter]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have hpos := (mem_Icc.mp hn).1; omega
  rw [roughTwist, roughIndicator_forbidden hw hr hn0]
  by_cases hg : isRough w r n <;> simp [hg]

end Erdos287.RoughMoebius
