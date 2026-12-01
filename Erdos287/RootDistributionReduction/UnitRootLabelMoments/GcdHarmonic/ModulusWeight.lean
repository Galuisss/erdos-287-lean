import Erdos287.RootDistributionReduction.UnitRootLabelMoments.GcdHarmonic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

/-- A symbolic divisor cost on the second true modulus can be split
among its common base and its two arithmetic labels. -/
theorem ratioDivisor_triple_pow_le (b a r K : ℕ) :
    ((b * a * r).divisors.card : ℝ) ^ K ≤
      (b.divisors.card : ℝ) ^ K * (a.divisors.card : ℝ) ^ K * (r.divisors.card : ℝ) ^ K := by
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast (ProgressionDivisors.card_divisors_mul_le (b * a) r).trans
    (Nat.mul_le_mul_right _ (ProgressionDivisors.card_divisors_mul_le b a))

/-- The extra divisor weight of the true second modulus retains a pure
polylogarithmic three-label bound, with every order kept symbolic. -/
theorem ratioGcd_triple_modulus_weighted_harmonic_le
    (b A₁ A₂ R J₁ J₂ J₃ K : ℕ) (hb : 0 < b) :
    (∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
      (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
        (r.divisors.card : ℝ) ^ J₃ * ((b * a₂ * r).divisors.card : ℝ) ^ K *
          Nat.gcd a₁ (b * a₂ * r) / ((a₁ : ℝ) * a₂ * r)) ≤
      (b.divisors.card : ℝ) ^ (J₁ + K + 1) * (1 + Real.log A₁) ^ (2 ^ J₁) *
        (1 + Real.log A₂) ^ (2 ^ (J₁ + J₂ + K + 1)) *
          (1 + Real.log R) ^ (2 ^ (J₁ + J₃ + K + 1)) := by
  calc
    _ ≤ ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
        (b.divisors.card : ℝ) ^ K *
          ((a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ (J₂ + K) *
            (r.divisors.card : ℝ) ^ (J₃ + K) * Nat.gcd a₁ (b * a₂ * r) /
              ((a₁ : ℝ) * a₂ * r)) := by
      apply sum_le_sum
      intro a₁ ha₁
      apply sum_le_sum
      intro a₂ ha₂
      apply sum_le_sum
      intro r hr
      calc
        _ = ((a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
            (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (b * a₂ * r) /
              ((a₁ : ℝ) * a₂ * r)) * ((b * a₂ * r).divisors.card : ℝ) ^ K := by ring
        _ ≤ ((a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
            (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (b * a₂ * r) /
              ((a₁ : ℝ) * a₂ * r)) *
                ((b.divisors.card : ℝ) ^ K * (a₂.divisors.card : ℝ) ^ K *
                  (r.divisors.card : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left (ratioDivisor_triple_pow_le b a₂ r K) (by positivity)
        _ = _ := by
          rw [pow_add (a₂.divisors.card : ℝ) J₂ K, pow_add (r.divisors.card : ℝ) J₃ K]
          ring
    _ = (b.divisors.card : ℝ) ^ K *
        ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
          (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ (J₂ + K) *
            (r.divisors.card : ℝ) ^ (J₃ + K) * Nat.gcd a₁ (b * a₂ * r) /
              ((a₁ : ℝ) * a₂ * r) := by simp only [mul_sum]
    _ ≤ (b.divisors.card : ℝ) ^ K *
        ((b.divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁) *
          (1 + Real.log A₂) ^ (2 ^ (J₁ + (J₂ + K) + 1)) *
            (1 + Real.log R) ^ (2 ^ (J₁ + (J₃ + K) + 1))) :=
      mul_le_mul_of_nonneg_left
        (ratioGcd_triple_divisor_harmonic_le b A₁ A₂ R J₁ (J₂ + K) (J₃ + K) hb) (by positivity)
    _ = _ := by
      rw [show J₁ + (J₂ + K) + 1 = J₁ + J₂ + K + 1 by omega,
        show J₁ + (J₃ + K) + 1 = J₁ + J₃ + K + 1 by omega,
        show J₁ + K + 1 = K + (J₁ + 1) by omega,
        pow_add (b.divisors.card : ℝ) K (J₁ + 1)]
      ring

/-- The weighted moment applies directly to every literal finite subfamily. -/
theorem ratioGcd_triple_modulus_weighted_harmonic_subfamily_le
    (b A₁ A₂ R J₁ J₂ J₃ K : ℕ) (hb : 0 < b) (S : Finset (ℕ × ℕ × ℕ))
    (hS : S ⊆ Icc 1 A₁ ×ˢ (Icc 1 A₂ ×ˢ Icc 1 R)) :
    (∑ p ∈ S, (p.1.divisors.card : ℝ) ^ J₁ * (p.2.1.divisors.card : ℝ) ^ J₂ *
      (p.2.2.divisors.card : ℝ) ^ J₃ * ((b * p.2.1 * p.2.2).divisors.card : ℝ) ^ K *
        Nat.gcd p.1 (b * p.2.1 * p.2.2) / ((p.1 : ℝ) * p.2.1 * p.2.2)) ≤
      (b.divisors.card : ℝ) ^ (J₁ + K + 1) * (1 + Real.log A₁) ^ (2 ^ J₁) *
        (1 + Real.log A₂) ^ (2 ^ (J₁ + J₂ + K + 1)) *
          (1 + Real.log R) ^ (2 ^ (J₁ + J₃ + K + 1)) := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans
  rw [sum_product]
  simp only [sum_product]
  exact ratioGcd_triple_modulus_weighted_harmonic_le b A₁ A₂ R J₁ J₂ J₃ K hb

end

end Erdos287.PairPrimeMoment
