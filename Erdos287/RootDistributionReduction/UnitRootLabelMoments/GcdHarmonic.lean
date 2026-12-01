import Erdos287.RootDistributionReduction.UnitRootLabelMoments.RatioFibres

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

/-- A fixed-modulus gcd harmonic moment with its exact divisor cost. -/
theorem ratioGcd_divisor_harmonic_le (A B J : ℕ) (hB : 0 < B) :
    (∑ a ∈ Icc 1 A, (a.divisors.card : ℝ) ^ J * Nat.gcd a B / a) ≤
      (B.divisors.card : ℝ) ^ (J + 1) * (1 + Real.log A) ^ (2 ^ J) := by
  by_cases hA : A = 0
  · subst A
    simp
  · have h := ProgressionDivisors.gcd_weighted_divisor_mean J B hB
      (show (1 : ℝ) ≤ A by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA)
      (Icc 1 A) (by simp only [Nat.floor_natCast]; exact Subset.rfl)
    simpa only [Nat.floor_natCast, Nat.gcd_comm B] using h

/-- The three genuine arithmetic labels have a pure polylogarithmic gcd moment. -/
theorem ratioGcd_triple_divisor_harmonic_le (b A₁ A₂ R J₁ J₂ J₃ : ℕ) (hb : 0 < b) :
    (∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
      (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
        (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (b * a₂ * r) /
          ((a₁ : ℝ) * a₂ * r)) ≤
      (b.divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁) *
        (1 + Real.log A₂) ^ (2 ^ (J₁ + J₂ + 1)) *
          (1 + Real.log R) ^ (2 ^ (J₁ + J₃ + 1)) := by
  have hL (X : ℕ) : 0 ≤ 1 + Real.log X := by
    have h := Real.log_natCast_nonneg X
    linarith only [h]
  have hfixed (a₂ : ℕ) (ha₂ : a₂ ∈ Icc 1 A₂) (r : ℕ) (hr : r ∈ Icc 1 R) :
      (∑ a₁ ∈ Icc 1 A₁,
        (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
          (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (b * a₂ * r) /
            ((a₁ : ℝ) * a₂ * r)) ≤
        ((b.divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁)) *
          ((a₂.divisors.card : ℝ) ^ (J₁ + J₂ + 1) / a₂) *
            ((r.divisors.card : ℝ) ^ (J₁ + J₃ + 1) / r) := by
    have hB : 0 < b * a₂ * r := Nat.mul_pos (Nat.mul_pos hb (mem_Icc.mp ha₂).1) (mem_Icc.mp hr).1
    have hτ : ((b * a₂ * r).divisors.card : ℝ) ≤
        (b.divisors.card : ℝ) * a₂.divisors.card * r.divisors.card := by
      exact_mod_cast (ProgressionDivisors.card_divisors_mul_le (b * a₂) r).trans
        (Nat.mul_le_mul_right _ (ProgressionDivisors.card_divisors_mul_le b a₂))
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ (J₁ + 1)
    calc
      _ = (((a₂.divisors.card : ℝ) ^ J₂ / a₂) * ((r.divisors.card : ℝ) ^ J₃ / r)) *
          ∑ a₁ ∈ Icc 1 A₁, (a₁.divisors.card : ℝ) ^ J₁ * Nat.gcd a₁ (b * a₂ * r) / a₁ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a₁ ha₁
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (((a₂.divisors.card : ℝ) ^ J₂ / a₂) * ((r.divisors.card : ℝ) ^ J₃ / r)) *
          (((b * a₂ * r).divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁)) :=
        mul_le_mul_of_nonneg_left (ratioGcd_divisor_harmonic_le A₁ (b * a₂ * r) J₁ hB) (by positivity)
      _ ≤ (((a₂.divisors.card : ℝ) ^ J₂ / a₂) * ((r.divisors.card : ℝ) ^ J₃ / r)) *
          (((b.divisors.card : ℝ) * a₂.divisors.card * r.divisors.card) ^ (J₁ + 1) *
            (1 + Real.log A₁) ^ (2 ^ J₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg (hL A₁) _)) (by positivity)
      _ = _ := by
        rw [show J₁ + J₂ + 1 = J₂ + (J₁ + 1) by omega,
          show J₁ + J₃ + 1 = J₃ + (J₁ + 1) by omega,
          pow_add (a₂.divisors.card : ℝ) J₂ (J₁ + 1),
          pow_add (r.divisors.card : ℝ) J₃ (J₁ + 1)]
        simp only [mul_pow, div_eq_mul_inv]
        ring
  calc
    _ = ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R, ∑ a₁ ∈ Icc 1 A₁,
        (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
          (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (b * a₂ * r) /
            ((a₁ : ℝ) * a₂ * r) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a₂ ha₂
      rw [sum_comm]
    _ ≤ ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
        ((b.divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁)) *
          ((a₂.divisors.card : ℝ) ^ (J₁ + J₂ + 1) / a₂) *
            ((r.divisors.card : ℝ) ^ (J₁ + J₃ + 1) / r) :=
      sum_le_sum fun a₂ ha₂ ↦ sum_le_sum fun r hr ↦ hfixed a₂ ha₂ r hr
    _ = ((b.divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁)) *
        (∑ a₂ ∈ Icc 1 A₂, (a₂.divisors.card : ℝ) ^ (J₁ + J₂ + 1) / a₂) *
          (∑ r ∈ Icc 1 R, (r.divisors.card : ℝ) ^ (J₁ + J₃ + 1) / r) := by
      rw [mul_assoc, sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro a₂ ha₂
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      ring
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (ratioDivisorHarmonic_nat_le A₂ _) (by positivity)
      · exact ratioDivisorHarmonic_nat_le R _
      · exact sum_nonneg fun _ _ ↦ by positivity
      · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hL A₁) _)) (pow_nonneg (hL A₂) _)

/-- Literal finite subfamilies inherit the complete three-label moment. -/
theorem ratioGcd_triple_divisor_harmonic_subfamily_le
    (b A₁ A₂ R J₁ J₂ J₃ : ℕ) (hb : 0 < b) (S : Finset (ℕ × ℕ × ℕ))
    (hS : S ⊆ Icc 1 A₁ ×ˢ (Icc 1 A₂ ×ˢ Icc 1 R)) :
    (∑ p ∈ S, (p.1.divisors.card : ℝ) ^ J₁ * (p.2.1.divisors.card : ℝ) ^ J₂ *
      (p.2.2.divisors.card : ℝ) ^ J₃ * Nat.gcd p.1 (b * p.2.1 * p.2.2) /
        ((p.1 : ℝ) * p.2.1 * p.2.2)) ≤
      (b.divisors.card : ℝ) ^ (J₁ + 1) * (1 + Real.log A₁) ^ (2 ^ J₁) *
        (1 + Real.log A₂) ^ (2 ^ (J₁ + J₂ + 1)) *
          (1 + Real.log R) ^ (2 ^ (J₁ + J₃ + 1)) := by
  classical
  apply (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans
  rw [sum_product]
  simp only [sum_product]
  exact ratioGcd_triple_divisor_harmonic_le b A₁ A₂ R J₁ J₂ J₃ hb

end

end Erdos287.PairPrimeMoment
