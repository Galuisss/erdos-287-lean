import Erdos287.WeightedBV.DivisorMean
import Erdos287.WeightedBV.ProgressionBound

/-! Explicit divisor-weighted Bombieri--Vinogradov means. -/

namespace Erdos287.WeightedBV

open scoped Classical
open Erdos287.BombieriVinogradov

/-- Actual progression error weighted by an arbitrary integral divisor power. -/
noncomputable def divisorWeightedMean (h : ℕ) (X : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ h * progressionDiscrepancy X q

theorem weighted_mean_sq_le (h : ℕ) (X : ℝ) (Q : ℕ) :
    divisorWeightedMean h X Q ^ 2 ≤
      meanProgressionDiscrepancy X Q * divisorWeightedMean (2 * h) X Q := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro q hq
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact progressionDiscrepancy_nonneg X q
  · intro q hq
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact mul_nonneg (by positivity) (progressionDiscrepancy_nonneg X q)
  · intro q _hq
    rw [show 2 * h = h * 2 by omega, pow_mul]
    exact le_of_eq (by ring)

theorem divisorWeightedMean_trivial (h : ℕ) {X : ℝ} (hX : 1 ≤ Real.log X)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X) :
    divisorWeightedMean h X Q ≤
      3 * X * Real.log X * (1 + Real.log Q) ^ (2 ^ (h + 1)) := by
  have hX0 : 0 ≤ X := (Nat.cast_nonneg Q).trans hQ
  have hL0 : 0 ≤ Real.log X := by linarith
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
        (q.divisors.card : ℝ) ^ h * (3 * X * Real.log X / q.totient) := by
      apply Finset.sum_le_sum
      intro q hq
      let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
      apply mul_le_mul_of_nonneg_left
        (progressionDiscrepancy_trivial hX q
          ((by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ Q).trans hQ))
        (by positivity)
    _ = 3 * X * Real.log X *
        (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) ^ h / q.totient) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _hq
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_divisor_pow_div_totient_le h Q) (by positivity)

/-- A finite, uniform divisor-weighted B1 bound, with the logarithmic exponent explicit. -/
theorem divisorWeightedMean_explicit (h : ℕ) {X d : ℝ}
    (hX : Real.exp 256 ≤ X) (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    divisorWeightedMean h X Q ≤
      10000000 * (1 + Real.log X) ^ (5 + 2 ^ (2 * h)) * X ^ (1 - d / 2) := by
  have hX2 := exp_256_two_le hX
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog256 : 256 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 256) hX
    simpa only [Real.log_exp] using this
  by_cases hQzero : Q = 0
  · subst Q
    simp only [divisorWeightedMean, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
    positivity
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQX : (Q : ℝ) ≤ X := hQ.trans <|
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 / 2 - d ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1)
  have hlQX := Real.log_le_log hQpos hQX
  have hL : 1 ≤ 1 + Real.log X := by linarith
  have hsecond : divisorWeightedMean (2 * h) X Q ≤
      3 * X * (1 + Real.log X) ^ (1 + 2 ^ (2 * h + 1)) := by
    calc
      _ ≤ 3 * X * Real.log X * (1 + Real.log Q) ^ (2 ^ (2 * h + 1)) :=
        divisorWeightedMean_trivial (2 * h) (by linarith) Q hQX
      _ ≤ 3 * X * (1 + Real.log X) * (1 + Real.log X) ^ (2 ^ (2 * h + 1)) := by gcongr; linarith
      _ = _ := by rw [pow_add, pow_one]; ring
  have hfirst := sub_square_root_mean hX hd hd' Q hQ
  have hsecond0 : 0 ≤ divisorWeightedMean (2 * h) X Q := by
    apply Finset.sum_nonneg
    intro q hq
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    exact mul_nonneg (by positivity) (progressionDiscrepancy_nonneg X q)
  have hprod : X ^ (1 - d) * X = X ^ (2 - d) := by
    calc
      _ = X ^ (1 - d) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have hsq : divisorWeightedMean h X Q ^ 2 ≤
      30000000000000 * (1 + Real.log X) ^ (9 + 2 ^ (2 * h + 1)) * X ^ (2 - d) := by
    calc
      _ ≤ meanProgressionDiscrepancy X Q * divisorWeightedMean (2 * h) X Q := weighted_mean_sq_le h X Q
      _ ≤ (10000000000000 * (1 + Real.log X) ^ 8 * X ^ (1 - d)) *
          (3 * X * (1 + Real.log X) ^ (1 + 2 ^ (2 * h + 1))) :=
        mul_le_mul hfirst hsecond hsecond0 (by positivity)
      _ = _ := by
        rw [show 9 + 2 ^ (2 * h + 1) = 8 + (1 + 2 ^ (2 * h + 1)) by omega, pow_add, ← hprod]
        ring
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ 30000000000000 * (1 + Real.log X) ^ (9 + 2 ^ (2 * h + 1)) * X ^ (2 - d) := hsq
    _ ≤ 100000000000000 * (1 + Real.log X) ^ (10 + 2 ^ (2 * h + 1)) * X ^ (2 - d) := by
      gcongr <;> norm_num
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hXpos.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (1 - d / 2) * 2 = 2 - d by ring]
      have he : 10 + 2 ^ (2 * h + 1) = (5 + 2 ^ (2 * h)) * 2 := by
        rw [pow_succ]
        omega
      rw [he]

end Erdos287.WeightedBV
