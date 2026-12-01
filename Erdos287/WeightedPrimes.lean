import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import BombieriVinogradov.Helpers.RealAnalysis.ReciprocalAbelSum

/-! A fully explicit logarithmically weighted prime reciprocal sum. -/

namespace Erdos287.WeightedPrimes

noncomputable section

open Finset Real

def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma sum_primeLog (N : ℕ) : ∑ n ∈ Icc 1 N, primeLog n = Chebyshev.theta N := by
  have hI : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [Chebyshev.theta, Nat.floor_natCast, hI, sum_filter, primeLog]

lemma sum_primeLog_div (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log p / p) = ∑ n ∈ Ioc 1 N, primeLog n / n := by
  have hP : (Ioc 1 N).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_lt, h.1⟩, h.2⟩⟩
  rw [← hP, sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [primeLog]
  split_ifs <;> simp

theorem sum_log_div_prime_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ Nat.primesLE N, Real.log p / p) ≤ Real.log 4 * (2 + Real.log N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hθ : Chebyshev.theta N / N ≤ Real.log 4 := by
    exact (div_le_iff₀ hNpos).mpr (Chebyshev.theta_le_log4_mul_x (by positivity))
  have hθ1 : Chebyshev.theta 1 = 0 := by
    simp [Chebyshev.theta, Finset.sum_filter]
  rw [sum_primeLog_div,
    _root_.BombieriVinogradov.RealAnalysis.sum_Ioc_div_eq_abel primeLog (by decide : 1 ≤ 1) hN]
  simp_rw [sum_primeLog]
  norm_num only [Nat.cast_one]
  rw [hθ1, zero_div, sub_zero]
  have hinner :
      (∑ j ∈ Ico 1 N, Chebyshev.theta j / ((j : ℝ) * ((j : ℝ) + 1))) ≤
        Real.log 4 * (1 + Real.log N) := by
    calc
      _ ≤ ∑ j ∈ Ico 1 N, Real.log 4 / ((j : ℝ) + 1) := by
        apply sum_le_sum
        intro j hj
        have hjpos : (0 : ℝ) < j := by
          exact_mod_cast (show 0 < j by have := (mem_Ico.mp hj).1; omega)
        have hθj := Chebyshev.theta_le_log4_mul_x (x := j) (by positivity)
        apply (div_le_iff₀ (mul_pos hjpos (by positivity))).mpr
        have heq : Real.log 4 / ((j : ℝ) + 1) * ((j : ℝ) * ((j : ℝ) + 1)) =
            Real.log 4 * j := by field_simp
        rw [heq]
        exact hθj
      _ ≤ ∑ j ∈ Ico 1 N, Real.log 4 / (j : ℝ) := by
        apply sum_le_sum
        intro j hj
        apply div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num))
          (by exact_mod_cast (show 0 < j by have := (mem_Ico.mp hj).1; omega)) (by linarith)
      _ ≤ ∑ j ∈ Icc 1 N, Real.log 4 / (j : ℝ) := by
        exact sum_le_sum_of_subset_of_nonneg (fun j hj =>
          mem_Icc.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.le⟩)
          (fun _ _ _ => by positivity)
      _ = Real.log 4 * ∑ j ∈ Icc 1 N, 1 / (j : ℝ) := by simp only [mul_sum, mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
          using harmonic_le_one_add_log N) (Real.log_nonneg (by norm_num))
  linarith

theorem sum_log_div_prime_le_two_log (N : ℕ) (hN : 6 ≤ Real.log N) :
    (∑ p ∈ Nat.primesLE N, Real.log p / p) ≤ 2 * Real.log N := by
  have hNpos : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    norm_num [this] at hN
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have h := sum_log_div_prime_le N (by omega)
  have hmul := mul_le_mul_of_nonneg_right hlog4 (show 0 ≤ 2 + Real.log N by linarith)
  nlinarith

theorem sum_log_div_primeFactors_le (D : ℕ) (hD : 0 < D) :
    (∑ p ∈ D.primeFactors, Real.log p / p) ≤ Real.log D := by
  have hlog : (∑ p ∈ D.primeFactors, Real.log p) =
      Real.log (∏ p ∈ D.primeFactors, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (0 : ℝ) < ∏ p ∈ D.primeFactors, (p : ℝ) := by
    exact prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ ≤ ∑ p ∈ D.primeFactors, Real.log p := by
      apply sum_le_sum
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      exact div_le_self (Real.log_nonneg hp1) hp1
    _ = Real.log (∏ p ∈ D.primeFactors, (p : ℝ)) := hlog
    _ ≤ _ := Real.log_le_log hprod (by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))

end

end Erdos287.WeightedPrimes
