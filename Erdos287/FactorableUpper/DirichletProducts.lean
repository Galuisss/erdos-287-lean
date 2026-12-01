import Erdos287.FactorableUpper.Capacity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.Basic

/-! Actual two-factor Dirichlet decompositions of each separated prime box. -/

namespace Erdos287.FactorableUpper

noncomputable section

open Finset

structure BoxFactor where
  coeff : ArithmeticFunction ℂ
  bound : ℝ
  one_le_bound : 1 ≤ bound
  norm_le_one : ∀ n, ‖coeff n‖ ≤ 1
  support_bound : ∀ n, coeff n ≠ 0 → (n : ℝ) ≤ bound

def boxWeight (bs : List BoxFactor) : ArithmeticFunction ℂ := (bs.map BoxFactor.coeff).prod

def boxBound (bs : List BoxFactor) : ℝ := (bs.map BoxFactor.bound).prod

theorem boxWeight_support (bs : List BoxFactor) {n : ℕ} (hn : boxWeight bs n ≠ 0) :
    (n : ℝ) ≤ boxBound bs := by
  induction bs generalizing n with
  | nil =>
    by_cases hn1 : n = 1
    · simp [hn1, boxBound]
    · simp [boxWeight, ArithmeticFunction.one_apply, hn1] at hn
  | cons b bs ih =>
    change (b.coeff * boxWeight bs) n ≠ 0 at hn
    rw [ArithmeticFunction.mul_apply] at hn
    obtain ⟨p, hp, hp0⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hb0, hbs0⟩ := mul_ne_zero_iff.mp hp0
    have hmul := mul_le_mul (b.support_bound p.1 hb0) (ih hbs0) (Nat.cast_nonneg p.2)
      (show 0 ≤ b.bound by linarith [b.one_le_bound])
    have heq : (p.1 : ℝ) * p.2 = n := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    simpa only [boxBound, List.map_cons, List.prod_cons, heq] using hmul

theorem norm_boxWeight (bs : List BoxFactor) (n : ℕ) :
    ‖boxWeight bs n‖ ≤ (n.divisors.card : ℝ) ^ bs.length := by
  induction bs generalizing n with
  | nil =>
    by_cases hn : n = 1 <;> simp [boxWeight, ArithmeticFunction.one_apply, hn]
  | cons b bs ih =>
    by_cases hn0 : n = 0
    · simp [hn0]
    change ‖(b.coeff * boxWeight bs) n‖ ≤ _
    rw [ArithmeticFunction.mul_apply]
    calc
      _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖b.coeff p.1‖ * ‖boxWeight bs p.2‖ := by
        simpa only [norm_mul] using norm_sum_le n.divisorsAntidiagonal
          (fun p => b.coeff p.1 * boxWeight bs p.2)
      _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) ^ bs.length := by
        apply sum_le_sum
        intro p hp
        have hpn := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hd : p.2 ∣ n := ⟨p.1, by simpa only [Nat.mul_comm] using hpn.symm⟩
        have hc : (p.2.divisors.card : ℝ) ≤ n.divisors.card := by
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hd)
        have hm := mul_le_mul (b.norm_le_one p.1) (ih p.2) (norm_nonneg _) (by norm_num)
        have hm' : ‖b.coeff p.1‖ * ‖boxWeight bs p.2‖ ≤ (p.2.divisors.card : ℝ) ^ bs.length := by
          simpa only [one_mul] using hm
        exact hm'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _)
      _ = (n.divisors.card : ℝ) * (n.divisors.card : ℝ) ^ bs.length := by
        rw [sum_const, nsmul_eq_mul, ← Nat.map_div_right_divisors (n := n), Finset.card_map]
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

theorem norm_boxWeight_of_length_le (bs : List BoxFactor) {j : ℕ} (hj : bs.length ≤ j) (n : ℕ) :
    ‖boxWeight bs n‖ ≤ (n.divisors.card : ℝ) ^ j := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hτ : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  exact (norm_boxWeight bs n).trans (pow_le_pow_right₀ hτ hj)

theorem boxWeight_partition {bs left right : List BoxFactor} (hp : (left ++ right).Perm bs) :
    boxWeight bs = boxWeight left * boxWeight right := by
  have hm := (hp.map BoxFactor.coeff).prod_eq
  simpa only [boxWeight, List.map_append, List.prod_append] using hm.symm

theorem boxWeight_factorization (bs : List BoxFactor) {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hbudget : capacityBudget (X * Y) 1 (bs.map BoxFactor.bound)) :
    ∃ f g : ArithmeticFunction ℂ, boxWeight bs = f * g ∧
      (∀ n, f n ≠ 0 → (n : ℝ) ≤ X) ∧ (∀ n, g n ≠ 0 → (n : ℝ) ≤ Y) ∧
      (∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ) ^ bs.length) ∧
      (∀ n, ‖g n‖ ≤ (n.divisors.card : ℝ) ^ bs.length) := by
  obtain ⟨left, right, hp, hl, hr⟩ := exists_labeled_capacity_partition BoxFactor.bound bs hX hY
    (fun b hb => lt_of_lt_of_le (by norm_num) b.one_le_bound) hbudget
  have hlength := hp.length_eq
  simp only [List.length_append] at hlength
  exact ⟨boxWeight left, boxWeight right, boxWeight_partition hp,
    (fun n hn => (boxWeight_support left hn).trans hl),
    (fun n hn => (boxWeight_support right hn).trans hr),
    norm_boxWeight_of_length_le left (by omega), norm_boxWeight_of_length_le right (by omega)⟩

end

end Erdos287.FactorableUpper
