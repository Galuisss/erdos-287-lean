import Erdos287.RootDistributionReduction.UnitRootLabelMoments.GcdHarmonic

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem log_nat_mono {r R : ℕ} (h : r ≤ R) : Real.log r ≤ Real.log R := by
  by_cases hr : r = 0
  · simpa only [hr, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg R
  · exact Real.log_le_log (show 0 < (r : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hr)
      (by exact_mod_cast h)

theorem maskDivisorCost_sum_le (A B R J : ℕ) (hA : 0 < A) (hB : 0 < B) :
    (∑ d ∈ Icc 1 R, (d.divisors.card : ℝ) ^ J *
      (((Nat.gcd (A * d) B : ℝ) / (((A * d : ℕ) : ℝ) * B)) *
        (B.divisors.card : ℝ) ^ J * (1 + Real.log (R / d : ℕ)) ^ (2 ^ J))) ≤
      ((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ (2 * J + 1) *
        (1 + Real.log R) ^ (2 ^ (J + 1)) := by
  have hfixed (d : ℕ) : (Nat.gcd (A * d) B : ℝ) ≤ (Nat.gcd A B : ℝ) * Nat.gcd d B := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.mul_pos (Nat.gcd_pos_of_pos_right A hB) (Nat.gcd_pos_of_pos_right d hB))
      (Nat.gcd_mul_left_dvd_mul_gcd B A d)
  have hlog (d : ℕ) : (1 + Real.log (R / d : ℕ)) ^ (2 ^ J) ≤ (1 + Real.log R) ^ (2 ^ J) := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [log_nat_mono (Nat.div_le_self R d)]) _
  calc
    _ ≤ ∑ d ∈ Icc 1 R,
        (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
          (1 + Real.log R) ^ (2 ^ J)) * ((d.divisors.card : ℝ) ^ J * Nat.gcd d B / d) := by
      apply sum_le_sum
      intro d hd
      calc
        _ ≤ (d.divisors.card : ℝ) ^ J *
          ((((Nat.gcd A B : ℝ) * Nat.gcd d B) / (((A * d : ℕ) : ℝ) * B)) *
            (B.divisors.card : ℝ) ^ J * (1 + Real.log R) ^ (2 ^ J)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hfixed d) (by positivity)) (by positivity))
            (hlog d) (by positivity) (by positivity)
        _ = _ := by simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]; ring
    _ = (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J)) *
          ∑ d ∈ Icc 1 R, (d.divisors.card : ℝ) ^ J * Nat.gcd d B / d := by rw [mul_sum]
    _ ≤ (((Nat.gcd A B : ℝ) / ((A : ℝ) * B)) * (B.divisors.card : ℝ) ^ J *
        (1 + Real.log R) ^ (2 ^ J)) *
          ((B.divisors.card : ℝ) ^ (J + 1) * (1 + Real.log R) ^ (2 ^ J)) :=
      mul_le_mul_of_nonneg_left (ratioGcd_divisor_harmonic_le R B J hB) (by positivity)
    _ = _ := by
      have hexp : 2 ^ (J + 1) = 2 ^ J + 2 ^ J := by rw [pow_succ]; omega
      rw [show 2 * J + 1 = J + (J + 1) by omega, pow_add, hexp, pow_add]
      ring

end

end Erdos287.PairPrimeMoment
