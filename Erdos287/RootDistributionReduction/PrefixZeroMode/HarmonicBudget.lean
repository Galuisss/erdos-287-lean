import Erdos287.RootDistributionReduction.PrefixZeroMode.DivisorPolylogBudget
import Erdos287.RootDistributionReduction.UnitRootLabelMoments.GcdHarmonic.ModulusWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem ratioGcd_common_base_modulus_harmonic_le
    (base A₁ A₂ R J₁ J₂ J₃ K : ℕ) (hbase : 0 < base) :
    (∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
      (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
        (r.divisors.card : ℝ) ^ J₃ * ((base * a₂ * r).divisors.card : ℝ) ^ K *
          Nat.gcd a₁ (a₂ * r) / ((base : ℝ) * a₁ * a₂ * r)) ≤
      ((base.divisors.card : ℝ) ^ K / base) * (1 + Real.log A₁) ^ (2 ^ J₁) *
        (1 + Real.log A₂) ^ (2 ^ (J₁ + J₂ + K + 1)) *
          (1 + Real.log R) ^ (2 ^ (J₁ + J₃ + K + 1)) := by
  have hb : 0 < (base : ℝ) := by exact_mod_cast hbase
  calc
    _ ≤ ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
        ((base.divisors.card : ℝ) ^ K / base) *
          ((a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ (J₂ + K) *
            (r.divisors.card : ℝ) ^ (J₃ + K) * Nat.gcd a₁ (a₂ * r) / ((a₁ : ℝ) * a₂ * r)) := by
      apply sum_le_sum
      intro a₁ ha₁
      apply sum_le_sum
      intro a₂ ha₂
      apply sum_le_sum
      intro r hr
      calc
        _ = ((a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
            (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (a₂ * r) /
              ((base : ℝ) * a₁ * a₂ * r)) * ((base * a₂ * r).divisors.card : ℝ) ^ K := by ring
        _ ≤ ((a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
            (r.divisors.card : ℝ) ^ J₃ * Nat.gcd a₁ (a₂ * r) /
              ((base : ℝ) * a₁ * a₂ * r)) *
            ((base.divisors.card : ℝ) ^ K * (a₂.divisors.card : ℝ) ^ K * (r.divisors.card : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left (ratioDivisor_triple_pow_le base a₂ r K) (by positivity)
        _ = _ := by rw [pow_add, pow_add]; ring
    _ = ((base.divisors.card : ℝ) ^ K / base) *
        ∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
          (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ (J₂ + K) *
            (r.divisors.card : ℝ) ^ (J₃ + K) * Nat.gcd a₁ (a₂ * r) / ((a₁ : ℝ) * a₂ * r) := by
      simp only [mul_sum]
    _ ≤ _ := by
      have hh := ratioGcd_triple_divisor_harmonic_le 1 A₁ A₂ R J₁ (J₂ + K) (J₃ + K) (by norm_num)
      simp only [one_mul, Nat.divisors_one, card_singleton, Nat.cast_one, one_pow] at hh
      have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (base.divisors.card : ℝ) ^ K / base)
      simpa only [mul_assoc, Nat.add_assoc] using h

theorem source_three_polylogs_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (A₁ A₂ R K₁ K₂ K₃ : ℕ)
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hK : K₁ + K₂ + K₃ ≤ 2 ^ (sieveDimension ^ 8)) :
    (1 + Real.log A₁) ^ K₁ * (1 + Real.log A₂) ^ K₂ * (1 + Real.log R) ^ K₃ ≤
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  let T : ℕ := ⌊N ^ (3 : ℕ)⌋₊
  have hT : (T : ℝ) ≤ N ^ (3 : ℕ) := Nat.floor_le (by positivity)
  have hlog (r : ℕ) (hr : (r : ℝ) ≤ N ^ (3 : ℕ)) : 1 + Real.log r ≤ 1 + Real.log T := by
    by_cases hr0 : r = 0
    · simp only [hr0, Nat.cast_zero, Real.log_zero, add_zero]
      linarith only [Real.log_natCast_nonneg T]
    · have hrp : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
      have hrt : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Nat.le_floor hr : r ≤ T)
      simpa only [add_comm] using add_le_add_left (Real.log_le_log hrp hrt) 1
  calc
    _ ≤ (1 + Real.log T) ^ K₁ * (1 + Real.log T) ^ K₂ * (1 + Real.log T) ^ K₃ := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (by positivity) (hlog A₁ hA₁) K₁)
          (pow_le_pow_left₀ (by positivity) (hlog A₂ hA₂) K₂) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) (hlog R hR) K₃) (by positivity) (by positivity)
    _ = (1 + Real.log T) ^ (K₁ + K₂ + K₃) := by rw [pow_add, pow_add]
    _ ≤ _ := source_divisor_polylog_M26 hN T (K₁ + K₂ + K₃) hT hK

theorem ratioGcd_common_base_modulus_harmonic_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (base A₁ A₂ R J₁ J₂ J₃ K : ℕ) (hbase : 0 < base)
    (hA₁ : (A₁ : ℝ) ≤ N ^ (3 : ℕ)) (hA₂ : (A₂ : ℝ) ≤ N ^ (3 : ℕ))
    (hR : (R : ℝ) ≤ N ^ (3 : ℕ))
    (hJ : 2 ^ J₁ + 2 ^ (J₁ + J₂ + K + 1) + 2 ^ (J₁ + J₃ + K + 1) ≤ 2 ^ (sieveDimension ^ 8)) :
    (∑ a₁ ∈ Icc 1 A₁, ∑ a₂ ∈ Icc 1 A₂, ∑ r ∈ Icc 1 R,
      (a₁.divisors.card : ℝ) ^ J₁ * (a₂.divisors.card : ℝ) ^ J₂ *
        (r.divisors.card : ℝ) ^ J₃ * ((base * a₂ * r).divisors.card : ℝ) ^ K *
          Nat.gcd a₁ (a₂ * r) / ((base : ℝ) * a₁ * a₂ * r)) ≤
      ((base.divisors.card : ℝ) ^ K / base) * Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  apply (ratioGcd_common_base_modulus_harmonic_le base A₁ A₂ R J₁ J₂ J₃ K hbase).trans
  have hh := mul_le_mul_of_nonneg_left
    (source_three_polylogs_M26 hN A₁ A₂ R (2 ^ J₁) (2 ^ (J₁ + J₂ + K + 1))
      (2 ^ (J₁ + J₃ + K + 1)) hA₁ hA₂ hR hJ)
    (by positivity : 0 ≤ (base.divisors.card : ℝ) ^ K / base)
  simpa only [mul_assoc] using hh

end

end Erdos287.PairPrimeMoment
