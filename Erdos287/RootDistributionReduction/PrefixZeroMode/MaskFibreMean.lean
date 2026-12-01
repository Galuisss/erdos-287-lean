import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskMaximal
import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskDivisorCost

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Erdos287.RatioAverage
open scoped Classical

/-- The complete varying left coprimality mask is paid by the original fixed-divisor
ratio means, with every divisor label summed and only explicit divisor moments left. -/
theorem coprime_mask_small_fibre_mean_le (A B R J M H : ℕ) (hA : 0 < A) (hB : 0 < B)
    (a b : ℕ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hmean : ∀ d ∈ Icc 1 R, ratioMean (divisorMaskedCoefficient A d a) b M H ≤ K) :
    (∑ r ∈ (Icc 1 R).filter (fun r ↦ Nat.gcd (A * r) B ≤ H),
      (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) *
        maximalRatioError (fun n ↦ if n.Coprime (A * r) then a n else 0) b M (Nat.gcd (A * r) B)) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 1) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) * K := by
  let E := fun d t ↦ maximalRatioError (divisorMaskedCoefficient A d a) b M (Nat.gcd ((A * d) * t) B)
  let C := fun d ↦ ((Nat.gcd (A * d) B : ℝ) / (((A * d : ℕ) : ℝ) * B)) *
    (B.divisors.card : ℝ) ^ J * (1 + Real.log (R / d : ℕ)) ^ (2 ^ J)
  have hE (d t : ℕ) : 0 ≤ E d t := by
    letI : NeZero (Nat.gcd ((A * d) * t) B) := ⟨(Nat.gcd_pos_of_pos_right _ hB).ne'⟩
    exact maximalRatioError_nonneg _ _ _ _
  have hfixed (d : ℕ) (hd : d ∈ Icc 1 R) :
      (∑ t ∈ Icc 1 (R / d), if Nat.gcd ((A * d) * t) B ≤ H then
        ( (d * t).divisors.card : ℝ) ^ J / (Nat.lcm ((A * d) * t) B : ℝ) * E d t else 0) ≤
      (d.divisors.card : ℝ) ^ J * C d * K := by
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    calc
      _ ≤ (d.divisors.card : ℝ) ^ J *
        ∑ t ∈ (Icc 1 (R / d)).filter (fun t ↦ Nat.gcd ((A * d) * t) B ≤ H),
          (t.divisors.card : ℝ) ^ J / (Nat.lcm ((A * d) * t) B : ℝ) * E d t := by
        rw [mul_sum, sum_filter]
        apply sum_le_sum
        intro t ht
        by_cases hg : Nat.gcd ((A * d) * t) B ≤ H
        · simp only [ite_eq_left hg]
          have hτ : ((d * t).divisors.card : ℝ) ^ J ≤
              (d.divisors.card : ℝ) ^ J * (t.divisors.card : ℝ) ^ J := by
            rw [← mul_pow]
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast ProgressionDivisors.card_divisors_mul_le d t
          calc
            _ ≤ (((d.divisors.card : ℝ) ^ J * (t.divisors.card : ℝ) ^ J) /
                (Nat.lcm ((A * d) * t) B : ℝ)) * E d t :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτ (by positivity)) (hE d t)
            _ = _ := by ring
        · simp [hg]
      _ ≤ (d.divisors.card : ℝ) ^ J * (C d *
          ratioMean (divisorMaskedCoefficient A d a) b M H) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ratioGcdFibre_small_maximal_le (A * d) B (R / d) J M H (Nat.mul_pos hA hd0) hB
          _ (filter_subset _ _) (fun t ht ↦ (mem_filter.mp ht).2) (divisorMaskedCoefficient A d a) b
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmean d hd) (by dsimp only [C]; positivity)
  calc
    _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r ↦ Nat.gcd (A * r) B ≤ H),
        (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) *
          ∑ d ∈ r.divisors, maximalRatioError (divisorMaskedCoefficient A d a) b M (Nat.gcd (A * r) B) := by
      apply sum_le_sum
      intro r hr
      letI : NeZero (Nat.gcd (A * r) B) := ⟨(Nat.gcd_pos_of_pos_right _ hB).ne'⟩
      exact mul_le_mul_of_nonneg_left
        (maximalRatioError_coprime_moebius_le M A _ (by have hh := (mem_Icc.mp (mem_filter.mp hr).1).1; omega) a b)
        (by positivity)
    _ = ∑ r ∈ Icc 1 R, ∑ d ∈ r.divisors,
        if Nat.gcd (A * r) B ≤ H then
          (r.divisors.card : ℝ) ^ J / (Nat.lcm (A * r) B : ℝ) *
            maximalRatioError (divisorMaskedCoefficient A d a) b M (Nat.gcd (A * r) B) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r hr
      by_cases hg : Nat.gcd (A * r) B ≤ H <;> simp only [hg, ite_true, ite_false, mul_sum, sum_const_zero]
    _ = ∑ d ∈ Icc 1 R, ∑ t ∈ Icc 1 (R / d),
        if Nat.gcd ((A * d) * t) B ≤ H then
          ((d * t).divisors.card : ℝ) ^ J / (Nat.lcm ((A * d) * t) B : ℝ) * E d t else 0 := by
      rw [divisor_label_hyperbola]
      simp only [E, Nat.mul_assoc]
    _ ≤ ∑ d ∈ Icc 1 R, (d.divisors.card : ℝ) ^ J * C d * K := sum_le_sum hfixed
    _ = (∑ d ∈ Icc 1 R, (d.divisors.card : ℝ) ^ J * C d) * K := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (maskDivisorCost_sum_le A B R J hA hB) hK

end

end Erdos287.PairPrimeMoment
