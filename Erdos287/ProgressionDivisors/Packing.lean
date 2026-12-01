import Mathlib

/-! Greedy packing of prime factors for the explicit progression divisor moment. -/

namespace Erdos287.ProgressionDivisors

theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem card_divisors_list_prod_le (l : List ℕ) :
    l.prod.divisors.card ≤ (l.map (fun n => n.divisors.card)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact (card_divisors_mul_le a l.prod).trans (Nat.mul_le_mul_left _ ih)

/-- Greedy multiplication leaves one tail block; every completed block exceeds the lower cutoff. -/
theorem bounded_chunks {y : ℝ} (hy : 1 ≤ y) (l : List ℕ)
    (hl : ∀ p ∈ l, 1 ≤ p ∧ (p : ℝ) ≤ y) :
    ∃ (a : ℕ) (g : List ℕ),
      1 ≤ a ∧ (a : ℝ) ≤ y ^ 2 ∧
        (∀ b ∈ g, y < (b : ℝ) ∧ (b : ℝ) ≤ y ^ 2) ∧ a * g.prod = l.prod := by
  induction l with
  | nil =>
    refine ⟨1, [], by norm_num, ?_, by simp, by simp⟩
    norm_num only [Nat.cast_one]
    nlinarith
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨a, g, ha, hacap, hg, hprod⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    by_cases hfit : ((a * p : ℕ) : ℝ) ≤ y ^ 2
    · refine ⟨a * p, g, one_le_mul ha hp.1, hfit, hg, ?_⟩
      simp only [List.prod_cons]
      rw [← hprod]
      ring
    · have halarge : y < (a : ℝ) := by
        by_contra! hh
        have hm := mul_le_mul hh hp.2 (by positivity : (0 : ℝ) ≤ p) (by linarith : 0 ≤ y)
        exact hfit (by simpa only [Nat.cast_mul, pow_two] using hm)
      have hpcap : (p : ℝ) ≤ y ^ 2 := hp.2.trans (by nlinarith : y ≤ y ^ 2)
      refine ⟨p, a :: g, hp.1, hpcap, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨halarge, hacap⟩
        · exact hg b hb
      · simp only [List.prod_cons]
        rw [hprod]

theorem real_pow_length_le_nat_prod {y : ℝ} (hy : 0 ≤ y) (l : List ℕ)
    (hl : ∀ p ∈ l, y ≤ (p : ℝ)) : y ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have ht := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons, pow_succ, List.prod_cons, Nat.cast_mul]
    exact (mul_le_mul ht hp hy (by positivity)).trans_eq (mul_comm _ _)

theorem card_divisors_prime_list_le (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    l.prod.divisors.card ≤ 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have ht := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    have hτ : p.divisors.card = 2 := by simp [hp.divisors, Ne.symm hp.ne_one]
    simpa only [List.prod_cons, List.length_cons, hτ, pow_succ, mul_comm] using
      (card_divisors_mul_le p l.prod).trans (Nat.mul_le_mul_left p.divisors.card ht)

end Erdos287.ProgressionDivisors
