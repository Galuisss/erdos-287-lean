import Erdos287.DIZeroFrequency.Ramanujan
import Mathlib.Data.Finset.NatDivisors

namespace Erdos287.DIZeroFrequency

noncomputable section
open Finset

/-- The common-divisor expansion needed for the zero-frequency modulus sum. -/
theorem gcd_le_divisor_sum (n c : ℕ) (hn : 0 < n) :
    (n.gcd c : ℝ) ≤ ∑ d ∈ n.divisors with d ∣ c, (d : ℝ) := by
  have hg : n.gcd c ∈ n.divisors.filter (· ∣ c) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left _ _, hn.ne'⟩, Nat.gcd_dvd_right _ _⟩
  exact single_le_sum (f := fun d : ℕ ↦ (d : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hg

/-- An interval containing only positive integers has at most `floor(T/d)` multiples of `d`. -/
theorem card_multiples_le (S : Finset ℕ) (d : ℕ) (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ c ∈ S, 0 < c ∧ (c : ℝ) ≤ T) :
    ((S.filter (d ∣ ·)).card : ℝ) ≤ T / d := by
  have hcard : (S.filter (d ∣ ·)).card ≤ ⌊T / d⌋₊ := by
    calc
      _ ≤ (Icc 1 ⌊T / d⌋₊).card := by
        apply card_le_card_of_injOn (fun c : ℕ ↦ c / d)
        · intro c hc
          have hcS := hS c (mem_filter.mp hc).1
          have hdc := (mem_filter.mp hc).2
          apply mem_Icc.mpr
          constructor
          · exact Nat.div_pos (Nat.le_of_dvd hcS.1 hdc) hd
          · apply Nat.le_floor
            have heq : ((c / d : ℕ) : ℝ) = c / d := Nat.cast_div hdc (by exact_mod_cast hd.ne')
            rw [heq]
            exact div_le_div_of_nonneg_right hcS.2 (Nat.cast_nonneg _)
        · intro c hc e he hce
          have hcD := (mem_filter.mp hc).2
          have heD := (mem_filter.mp he).2
          dsimp only at hce
          calc
            c = d * (c / d) := (Nat.mul_div_cancel' hcD).symm
            _ = d * (e / d) := by rw [hce]
            _ = e := Nat.mul_div_cancel' heD
      _ ≤ _ := by simp
  exact (by exact_mod_cast hcard : ((S.filter (d ∣ ·)).card : ℝ) ≤ ⌊T / d⌋₊).trans
    (Nat.floor_le (div_nonneg hT (Nat.cast_nonneg _)))

/-- The complete `c`-interval cost is ten times the divisor count. -/
theorem sum_gcd_div_le (S : Finset ℕ) {C : ℝ} (hC : 0 < C)
    (hS : ∀ c ∈ S, 0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C)
    (n : ℕ) (hn : 0 < n) :
    (∑ c ∈ S, (n.gcd c : ℝ) / c) ≤ 10 * n.divisors.card := by
  have hinner (d : ℕ) (hd : 0 < d) :
      (∑ c ∈ S with d ∣ c, (d : ℝ) / c) ≤ 10 := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    calc
      _ ≤ ∑ _c ∈ S with d ∣ _c, 2 * (d : ℝ) / C := by
        apply sum_le_sum
        intro c hc
        have hc' := hS c (mem_filter.mp hc).1
        have hcR : (0 : ℝ) < c := by exact_mod_cast hc'.1
        apply (div_le_div_iff₀ hcR hC).mpr
        nlinarith [mul_le_mul_of_nonneg_left hc'.2.1 hdR.le]
      _ = ((S.filter (d ∣ ·)).card : ℝ) * (2 * (d : ℝ) / C) := by simp
      _ ≤ (5 * C / d) * (2 * (d : ℝ) / C) :=
        mul_le_mul_of_nonneg_right
          (card_multiples_le S d hd (by positivity) (fun c hc ↦ ⟨(hS c hc).1, (hS c hc).2.2⟩))
          (by positivity)
      _ = 10 := by field_simp; ring
  calc
    _ ≤ ∑ c ∈ S, ∑ d ∈ n.divisors, if d ∣ c then (d : ℝ) / c else 0 := by
      apply sum_le_sum
      intro c hc
      have hh := div_le_div_of_nonneg_right (gcd_le_divisor_sum n c hn) (Nat.cast_nonneg c)
      simpa only [sum_div, sum_filter, ite_div, zero_div] using hh
    _ = ∑ d ∈ n.divisors, ∑ c ∈ S with d ∣ c, (d : ℝ) / c := by
      simp_rw [sum_filter]
      exact sum_comm
    _ ≤ ∑ _d ∈ n.divisors, (10 : ℝ) :=
      sum_le_sum (fun d hd ↦ hinner d (Nat.pos_of_mem_divisors hd))
    _ = _ := by simp; ring

end

end Erdos287.DIZeroFrequency
