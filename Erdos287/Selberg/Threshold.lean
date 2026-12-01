import Erdos287.Selberg.PrimeDensity
import Erdos287.Mertens.Threshold

/-! The small-prime square sieve and its explicit loss at `M26`. -/

namespace Erdos287.Selberg

noncomputable section

open Real

attribute [local irreducible] sieveDimension M26

def smallPrimeLevel (N : ℝ) : ℕ := ⌊N ^ (1 / (2 * (10 : ℝ) ^ 8))⌋₊

lemma log_floor_lower {x : ℝ} (hx : 0 < x) (hlog : 2 ≤ log x) :
    log x - 1 ≤ log (⌊x⌋₊ : ℝ) := by
  have hx2 : 2 ≤ x := by linarith [log_le_sub_one_of_pos hx]
  have hf1 : (1 : ℝ) ≤ ⌊x⌋₊ := by
    exact_mod_cast (Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ x))
  have hxf : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hl := log_le_log hx hxf
  rw [log_mul (by norm_num) (by linarith : (⌊x⌋₊ : ℝ) ≠ 0)] at hl
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem smallPrime_scales_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    2 ≤ smallPrimeLevel N ∧
      6 ≤ log (Mertens.smallSieveCutoff N : ℝ) ∧
      4 * log (Mertens.smallSieveCutoff N : ℝ) ≤
        (1 / (10 : ℝ) ^ 9) * log (smallPrimeLevel N : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := two_pow_le_log_of_M26_quarter_le (e := 100)
    (by have := threshold_exponent_ge_1024; omega) hN
  have hvl : (10 : ℝ) ^ 20 ≤ log N := (by norm_num : (10 : ℝ) ^ 20 ≤ 2 ^ 100).trans hv
  have hRlog : (4 / (10 : ℝ) ^ 9) * log N ≤ log (smallPrimeLevel N : ℝ) := by
    have hy : 2 ≤ log (N ^ (1 / (2 * (10 : ℝ) ^ 8))) := by
      rw [log_rpow hN0]
      norm_num at hvl ⊢
      linarith
    have hf := log_floor_lower (Real.rpow_pos_of_pos hN0 _) hy
    rw [log_rpow hN0] at hf
    change (4 / (10 : ℝ) ^ 9) * log N ≤ log (smallPrimeLevel N : ℝ)
    change (1 / (2 * (10 : ℝ) ^ 8)) * log N - 1 ≤ log (smallPrimeLevel N : ℝ) at hf
    norm_num at hvl hf ⊢
    linarith
  have hR2 : 2 ≤ smallPrimeLevel N := by
    have hl : 2 ≤ log (smallPrimeLevel N : ℝ) := by
      norm_num at hvl hRlog ⊢
      linarith
    have hp : 0 < smallPrimeLevel N := by
      by_contra h
      have hz : smallPrimeLevel N = 0 := by omega
      norm_num [hz] at hl
    exact_mod_cast hl.trans (log_le_self (by exact_mod_cast hp.le))
  have hu := Mertens.log_smallSieveCutoff_M26 hN
  have hu0 : (0 : ℝ) < Mertens.smallSieveCutoff N := by
    have h := (Mertens.smallSieveCutoff_bounds_M26 hN).1
    linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
  have hulog : log (Mertens.smallSieveCutoff N : ℝ) ≤
      (1 / (10 : ℝ) ^ 18) * log N := by
    have hf := Nat.floor_le (Real.rpow_nonneg hN0.le (1 / (10 : ℝ) ^ 18))
    have hh := log_le_log hu0 hf
    rwa [log_rpow hN0] at hh
  refine ⟨hR2, by linarith [show (6 : ℝ) ≤ 10 ^ 12 by norm_num], ?_⟩
  have hr := mul_le_mul_of_nonneg_left hRlog (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 9)
  norm_num at hulog hr ⊢
  linarith

theorem smallPrime_main_M26 (S : BoundingSieve) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hPu : ∀ p ∈ S.prodPrimes.primeFactors, p ≤ Mertens.smallSieveCutoff N)
    (hν : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1)) :
    (∑ d ∈ S.prodPrimes.divisors, expandedCoefficient S (smallPrimeLevel N) d * S.nu d) ≤
      survivalProduct S / (1 - (1 / (10 : ℝ) ^ 9)) := by
  obtain ⟨hR, hu, hscale⟩ := smallPrime_scales_M26 hN
  exact primeDensity_main_le S hu hR hPu hν (by norm_num) hscale

end

end Erdos287.Selberg
