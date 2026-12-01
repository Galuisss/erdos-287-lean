import Erdos287.Selberg.Finite

/-! The exact divisor expansion and sifted-set majorization of the finite square weight. -/

namespace Erdos287.Selberg

noncomputable section

open Finset

private lemma enlarge_divisors (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
      if d = Nat.lcm d₁ d₂ then f d₁ d₂ d else 0) =
      ∑ d ∈ n.divisors, ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
        if d = Nat.lcm d₁ d₂ then f d₁ d₂ d else 0 := by
  congr! 1 with d hd
  rw [Nat.mem_divisors] at hd
  suffices ∀ d₁ d₂, (d₁ ∣ d ∧ d₂ ∣ d ∧ d = Nat.lcm d₁ d₂) =
      (d = Nat.lcm d₁ d₂) by
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ite_sum_zero,
      ← ite_and, this]
  simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]

theorem sum_divisors_lambdaSquared (w : ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, BoundingSieve.lambdaSquared w d) =
      (∑ d ∈ n.divisors, w d) ^ 2 := by
  unfold BoundingSieve.lambdaSquared
  rw [enlarge_divisors, sum_comm]
  calc
    _ = ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors, w d₁ * w d₂ := by
      apply sum_congr rfl
      intro d₁ hd₁
      rw [sum_comm]
      apply sum_congr rfl
      intro d₂ hd₂
      apply sum_ite_eq_of_mem'
      exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁)
        (Nat.dvd_of_mem_divisors hd₂), (Nat.mem_divisors.mp hd₁).2⟩
    _ = _ := by rw [sq, sum_mul]; simp_rw [mul_sum]

theorem squareWeight_eq_divisor_sum (S : BoundingSieve) (R n : ℕ) :
    squareWeight S R n = ∑ d ∈ n.divisors, expandedCoefficient S R d :=
  (sum_divisors_lambdaSquared _ _).symm

theorem squareWeight_coprime (S : BoundingSieve) {R n : ℕ} (hR : 1 ≤ R) (hn : 0 < n)
    (hcop : n.Coprime S.prodPrimes) : squareWeight S R n = 1 := by
  have hs : (∑ d ∈ n.divisors, truncatedSelbergOptimalLambda S R d) = 1 := by
    rw [← truncatedSelbergOptimalLambda_one S hR]
    apply sum_eq_single 1
    · intro d hd hd1
      by_contra hcoeff
      obtain ⟨hdP, hdR⟩ := truncatedSelbergOptimalLambda_support hcoeff
      have hdg : d ∣ Nat.gcd n S.prodPrimes := Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hdP
      rw [hcop.gcd_eq_one] at hdg
      exact hd1 (Nat.dvd_one.mp hdg)
    · intro h
      exact (h (Nat.one_mem_divisors.mpr hn.ne')).elim
  rw [squareWeight, hs]
  norm_num

theorem squareWeight_majorant (S : BoundingSieve) {R : ℕ} (hR : 1 ≤ R)
    {n : ℕ} (hn : 0 < n) :
    (if n.Coprime S.prodPrimes then (1 : ℝ) else 0) ≤ squareWeight S R n := by
  split_ifs with h
  · rw [squareWeight_coprime S hR hn h]
  · exact squareWeight_nonneg _ _ _

end

end Erdos287.Selberg
