import Erdos287.Selberg.Truncation
import Erdos287.WeightedPrimes

/-! The finite small-prime logarithmic budget for the density `1 / (p - 1)`. -/

namespace Erdos287.Selberg

noncomputable section

open Finset Real

theorem primeLogMean_le_four_log (S : BoundingSieve) {u : ℕ} (hu : 6 ≤ log (u : ℝ))
    (hPu : ∀ p ∈ S.prodPrimes.primeFactors, p ≤ u)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1)) :
    primeLogMean S ≤ 4 * log (u : ℝ) := by
  have hsub : S.prodPrimes.primeFactors ⊆ Nat.primesLE u := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hPu p hp, Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ ≤ ∑ p ∈ S.prodPrimes.primeFactors, 2 * (log (p : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hg : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
        apply (div_le_div_iff₀ hpm hp0).mpr
        linarith
      rw [hν p hp]
      convert mul_le_mul_of_nonneg_right hg (log_nonneg (by linarith : (1 : ℝ) ≤ p))
        using 1 <;> ring
    _ ≤ ∑ p ∈ Nat.primesLE u, 2 * (log (p : ℝ) / p) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp hpn
      exact mul_nonneg (by norm_num) (div_nonneg
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)) (Nat.cast_nonneg p))
    _ = 2 * ∑ p ∈ Nat.primesLE u, log (p : ℝ) / p := (mul_sum _ _ _).symm
    _ ≤ 2 * (2 * log (u : ℝ)) := mul_le_mul_of_nonneg_left
      (WeightedPrimes.sum_log_div_prime_le_two_log u hu) (by norm_num)
    _ = _ := by ring

theorem primeDensity_main_le (S : BoundingSieve) {u R : ℕ}
    (hu : 6 ≤ log (u : ℝ)) (hR : 2 ≤ R)
    (hPu : ∀ p ∈ S.prodPrimes.primeFactors, p ≤ u)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1))
    {ε : ℝ} (hε : ε < 1) (hscale : 4 * log (u : ℝ) ≤ ε * log (R : ℝ)) :
    (∑ d ∈ S.prodPrimes.divisors, expandedCoefficient S R d * S.nu d) ≤
      survivalProduct S / (1 - ε) := by
  rw [expandedCoefficient_main S (by omega)]
  exact truncatedMain_le_survival S hR hε
    ((primeLogMean_le_four_log S hu hPu hν).trans hscale)

end

end Erdos287.Selberg
