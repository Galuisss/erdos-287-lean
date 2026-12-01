import Erdos287.RootDistributionReduction.PrefixZeroMode.HarmonicBudget
import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskDivisorCost

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

/-- All four positive arithmetic labels of the zero mode after the first WF
fibre has been summed. The common fixed modulus and the outer WF factor remain exact. -/
def zeroModeDivisorLabelMass (F S A₁ A₂ R E J K : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 S, ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
    (s.divisors.card : ℝ) ^ (2 * J) * (a₁.divisors.card : ℝ) ^ E *
      (a₂.divisors.card : ℝ) ^ E * (r.divisors.card : ℝ) ^ J *
        ((F * s * a₂ * r).divisors.card : ℝ) ^ K * Nat.gcd a₁ (a₂ * r) /
          ((F : ℝ) * s * a₁ * a₂ * r)

theorem zeroModeDivisorLabelMass_le (F S A₁ A₂ R E J K : ℕ) (hF : 0 < F) :
    zeroModeDivisorLabelMass F S A₁ A₂ R E J K ≤
      ((F.divisors.card : ℝ) ^ K / F) * (1 + Real.log S) ^ (2 ^ (2 * J + K)) *
        (1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (2 * E + K + 1)) *
          (1 + Real.log R) ^ (2 ^ (E + J + K + 1)) := by
  have hs (s : ℕ) (hs : s ∈ Icc 1 S) :
      (∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
        (s.divisors.card : ℝ) ^ (2 * J) * (a₁.divisors.card : ℝ) ^ E *
          (a₂.divisors.card : ℝ) ^ E * (r.divisors.card : ℝ) ^ J *
            ((F * s * a₂ * r).divisors.card : ℝ) ^ K * Nat.gcd a₁ (a₂ * r) /
              ((F : ℝ) * s * a₁ * a₂ * r)) ≤
      ((F.divisors.card : ℝ) ^ K / F) * ((s.divisors.card : ℝ) ^ (2 * J + K) / s) *
        ((1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (2 * E + K + 1)) *
          (1 + Real.log R) ^ (2 ^ (E + J + K + 1))) := by
    have hs0 : 0 < s := (mem_Icc.mp hs).1
    have hbase := ratioGcd_common_base_modulus_harmonic_le (F * s) A₁ A₂ R E E J K (Nat.mul_pos hF hs0)
    have hτ : ((F * s).divisors.card : ℝ) ^ K ≤ (F.divisors.card : ℝ) ^ K * (s.divisors.card : ℝ) ^ K := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast ProgressionDivisors.card_divisors_mul_le F s
    calc
      _ = (s.divisors.card : ℝ) ^ (2 * J) *
          ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
            (a₁.divisors.card : ℝ) ^ E * (a₂.divisors.card : ℝ) ^ E * (r.divisors.card : ℝ) ^ J *
              ((F * s * a₂ * r).divisors.card : ℝ) ^ K * Nat.gcd a₁ (a₂ * r) /
                ((((F * s : ℕ) : ℝ)) * a₁ * a₂ * r) := by
        simp only [mul_sum, Nat.cast_mul]
        apply sum_congr rfl
        intro a₁ ha₁
        apply sum_congr rfl
        intro a₂ ha₂
        apply sum_congr rfl
        intro r hr
        ring
      _ ≤ (s.divisors.card : ℝ) ^ (2 * J) *
          (((F * s).divisors.card : ℝ) ^ K / (F * s : ℕ)) *
            ((1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (E + E + K + 1)) *
              (1 + Real.log R) ^ (2 ^ (E + J + K + 1))) := by
        have hh := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (s.divisors.card : ℝ) ^ (2 * J))
        simpa only [mul_assoc] using hh
      _ ≤ (s.divisors.card : ℝ) ^ (2 * J) *
          (((F.divisors.card : ℝ) ^ K * (s.divisors.card : ℝ) ^ K) / (F * s : ℕ)) *
            ((1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (E + E + K + 1)) *
              (1 + Real.log R) ^ (2 ^ (E + J + K + 1))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτ (by positivity)) (by positivity)
      _ = _ := by
        rw [show 2 * E = E + E by omega, pow_add]
        simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
        ring
  calc
    _ ≤ ∑ s ∈ Icc 1 S,
        ((F.divisors.card : ℝ) ^ K / F) * ((s.divisors.card : ℝ) ^ (2 * J + K) / s) *
          ((1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (2 * E + K + 1)) *
            (1 + Real.log R) ^ (2 ^ (E + J + K + 1))) := sum_le_sum hs
    _ = ((F.divisors.card : ℝ) ^ K / F) *
        (∑ s ∈ Icc 1 S, (s.divisors.card : ℝ) ^ (2 * J + K) / s) *
          ((1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (2 * E + K + 1)) *
            (1 + Real.log R) ^ (2 ^ (E + J + K + 1))) := by rw [← sum_mul, mul_sum]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ratioDivisorHarmonic_nat_le S (2 * J + K))
          (by positivity : 0 ≤ (F.divisors.card : ℝ) ^ K / F))
        (by positivity : 0 ≤ (1 + Real.log A₁) ^ (2 ^ E) * (1 + Real.log A₂) ^ (2 ^ (2 * E + K + 1)) *
          (1 + Real.log R) ^ (2 ^ (E + J + K + 1)))
      simpa only [mul_assoc] using hh

end

end Erdos287.PairPrimeMoment
