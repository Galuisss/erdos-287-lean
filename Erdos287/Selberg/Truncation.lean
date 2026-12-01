import Erdos287.Selberg.Denominator

/-! Markov's bound for the exact finite Selberg denominator. -/

namespace Erdos287.Selberg

noncomputable section

open Finset Real

def primeLogMean (S : BoundingSieve) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors, S.nu p * log (p : ℝ)

theorem truncatedDenominator_lower (S : BoundingSieve) {R : ℕ} (hR : 2 ≤ R) :
    fullDenominator S * (1 - primeLogMean S / log (R : ℝ)) ≤
      truncatedSelbergDenominator S R := by
  let T := S.prodPrimes.divisors.filter (fun d => R < d)
  have hsplit : fullDenominator S = truncatedSelbergDenominator S R +
      ∑ d ∈ T, S.selbergTerms d := by
    dsimp [fullDenominator, truncatedSelbergDenominator, truncatedSelbergCarrier, T]
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    by_cases hdR : d ≤ R
    · simp [hdR, Nat.not_lt.mpr hdR]
    · simp [hdR, Nat.lt_of_not_ge hdR]
  have hlogR : 0 < log (R : ℝ) := log_pos (by exact_mod_cast (show 1 < R by omega))
  have htail : log (R : ℝ) * (∑ d ∈ T, S.selbergTerms d) ≤
      fullDenominator S * primeLogMean S := by
    rw [primeLogMean, ← logarithmic_first_moment, mul_sum]
    calc
      _ ≤ ∑ d ∈ T, S.selbergTerms d * log (d : ℝ) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdP, hdR⟩ := mem_filter.mp hd
        have hg := (S.selbergTerms_pos (Nat.dvd_of_mem_divisors hdP)).le
        have hl := log_le_log (by exact_mod_cast (show 0 < R by omega))
          (by exact_mod_cast hdR.le : (R : ℝ) ≤ d)
        nlinarith
      _ ≤ ∑ d ∈ S.prodPrimes.divisors, S.selbergTerms d * log (d : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro d hd hdn
        have hdpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
          (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
        exact mul_nonneg (S.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
          (log_nonneg (by exact_mod_cast hdpos))
  have ht : (∑ d ∈ T, S.selbergTerms d) ≤
      fullDenominator S * primeLogMean S / log (R : ℝ) :=
    (le_div_iff₀ hlogR).mpr (by simpa only [mul_comm] using htail)
  calc
    _ = fullDenominator S - fullDenominator S * primeLogMean S / log (R : ℝ) := by ring
    _ ≤ fullDenominator S - (∑ d ∈ T, S.selbergTerms d) := sub_le_sub_left ht _
    _ = _ := by linarith only [hsplit]

theorem truncatedMain_le_survival (S : BoundingSieve) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε : ε < 1) (hmean : primeLogMean S ≤ ε * log (R : ℝ)) :
    1 / truncatedSelbergDenominator S R ≤ survivalProduct S / (1 - ε) := by
  have hlogR : 0 < log (R : ℝ) := log_pos (by exact_mod_cast (show 1 < R by omega))
  have hratio : primeLogMean S / log (R : ℝ) ≤ ε := (div_le_iff₀ hlogR).mpr hmean
  have hG := fullDenominator_pos S
  have hl : (1 - ε) * fullDenominator S ≤ truncatedSelbergDenominator S R := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hratio 1) hG.le
    have h' : (1 - ε) * fullDenominator S ≤
        fullDenominator S * (1 - primeLogMean S / log (R : ℝ)) := by
      simpa only [mul_comm] using h
    exact h'.trans (truncatedDenominator_lower S hR)
  have ht := one_div_le_one_div_of_le (mul_pos (by linarith : 0 < 1 - ε) hG) hl
  apply ht.trans_eq
  rw [fullDenominator_eq]
  have hV := survivalProduct_pos S
  field_simp

end

end Erdos287.Selberg
