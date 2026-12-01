import Erdos287.RatioAverage.Assembly
import Erdos287.WeightedBV.DivisorMean

/-! Actual coefficient masses from explicit integral divisor moments. -/

namespace Erdos287.RatioAverage

open scoped Classical
open _root_.BombieriVinogradov.VaughanMeanValue
open Erdos287.WeightedBV

theorem sum_divisor_pow_le (r M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r) ≤
      M * (1 + Real.log M) ^ (2 ^ r) := by
  by_cases hM : M = 0
  · subst M
    simp
  have hM1 : 1 ≤ M := by omega
  have hI : Finset.Ioc 0 M = Finset.Icc 1 M := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (orderedDivisor (2 ^ r) n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast divisor_pow_le_ordered r (Finset.mem_Icc.mp hn).1
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * ((orderedDivisor (2 ^ r) n : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnM : (n : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hh := mul_le_mul_of_nonneg_right hnM
        (by positivity : 0 ≤ (orderedDivisor (2 ^ r) n : ℝ) / n)
      rw [mul_div_cancel₀ _ hnpos.ne'] at hh
      simpa only [mul_comm] using hh
    _ = (M : ℝ) * (∑ n ∈ Finset.Icc 1 M, (orderedDivisor (2 ^ r) n : ℝ) / n) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
      simpa only [Nat.floor_natCast, hI] using
        sum_orderedDivisor_div_le_real (2 ^ r) (show (1 : ℝ) ≤ M by exact_mod_cast hM1)

theorem sum_divisor_sixteenth_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 16) ≤
      M * (1 + Real.log M) ^ 65536 := by
  simpa only [show (2 : ℕ) ^ 16 = 65536 from rfl] using sum_divisor_pow_le 16 M

noncomputable def coefficientL1 (a : ℕ → ℂ) (M : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 M, ‖a n‖

theorem coefficientL1_nonneg (a : ℕ → ℂ) (M : ℕ) : 0 ≤ coefficientL1 a M :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coefficientL1_divisor_bound (a : ℕ → ℂ) (M : ℕ) {v : ℝ}
    (hv : 0 ≤ v) (hlog : Real.log M ≤ v)
    (ha : ∀ n ∈ Finset.Icc 1 M, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    coefficientL1 a M ≤ (M : ℝ) * (2 + v) ^ 264 := by
  have hlogM : 0 ≤ Real.log M := by
    by_cases hM : M = 0
    · simp [hM]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8 := Finset.sum_le_sum ha
    _ = (2 + v) ^ 8 * (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 8) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 + v) ^ 8 * ((M : ℝ) * (1 + Real.log M) ^ 256) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [show (2 : ℕ) ^ 8 = 256 from rfl] using sum_divisor_pow_le 8 M
    _ ≤ (2 + v) ^ 8 * ((M : ℝ) * (2 + v) ^ 256) := by gcongr; linarith
    _ = _ := by
      rw [show 264 = 8 + 256 from rfl, pow_add]
      exact mul_left_comm _ _ _

theorem coefficientMass_divisor_bound (a : ℕ → ℂ) (M : ℕ) {v : ℝ}
    (hv : 0 ≤ v) (hlog : Real.log M ≤ v)
    (ha : ∀ n ∈ Finset.Icc 1 M, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    coefficientMass a M ≤ (M : ℝ) * (2 + v) ^ 65552 := by
  have hL : 0 ≤ 2 + v := by linarith
  have hlogM : 0 ≤ Real.log M := by
    by_cases hM : M = 0
    · simp [hM]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 M, (2 + v) ^ 16 * (n.divisors.card : ℝ) ^ 16 := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := pow_le_pow_left₀ (norm_nonneg (a n)) (ha n hn) 2
      simpa only [mul_pow, ← pow_mul, show (8 : ℕ) * 2 = 16 by norm_num] using hh
    _ = (2 + v) ^ 16 * (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ 16) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 + v) ^ 16 * ((M : ℝ) * (1 + Real.log M) ^ 65536) := by
      gcongr
      exact sum_divisor_sixteenth_le M
    _ ≤ (2 + v) ^ 16 * ((M : ℝ) * (2 + v) ^ 65536) := by gcongr; linarith
    _ = _ := by
      rw [show 65552 = 16 + 65536 from rfl, pow_add]
      exact mul_left_comm _ _ _

theorem coefficientMass_product_bound (a b : ℕ → ℂ) (M : ℕ) {v : ℝ}
    (hv : 0 ≤ v) (hlog : Real.log M ≤ v)
    (ha : ∀ n ∈ Finset.Icc 1 M, ‖a n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8)
    (hb : ∀ n ∈ Finset.Icc 1 M, ‖b n‖ ≤ (2 + v) ^ 8 * (n.divisors.card : ℝ) ^ 8) :
    Real.sqrt (coefficientMass a M) * Real.sqrt (coefficientMass b M) ≤
      (M : ℝ) * (2 + v) ^ 65552 := by
  have hB : 0 ≤ (M : ℝ) * (2 + v) ^ 65552 := by positivity
  calc
    _ ≤ Real.sqrt ((M : ℝ) * (2 + v) ^ 65552) *
        Real.sqrt ((M : ℝ) * (2 + v) ^ 65552) := by
      gcongr
      · exact coefficientMass_divisor_bound a M hv hlog ha
      · exact coefficientMass_divisor_bound b M hv hlog hb
    _ = _ := Real.mul_self_sqrt hB

end Erdos287.RatioAverage
