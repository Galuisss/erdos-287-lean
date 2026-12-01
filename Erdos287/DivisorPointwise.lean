import Erdos287.WeightedBV.DivisorMean
import Erdos287.CommonScale

/-! Uniform divisor bounds for every integer below the cubic scale at `M26`. -/

namespace Erdos287

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem divisor_power_pointwise (r : ℕ) {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ^ r ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (2 ^ r) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmean := WeightedBV.sum_orderedDivisor_div_le_real (2 ^ r) hn1
  have hmem : n ∈ Ioc 0 ⌊(n : ℝ)⌋₊ := by simp [hn]
  have hsingle : (WeightedBV.orderedDivisor (2 ^ r) n : ℝ) / n ≤
      ∑ a ∈ Ioc 0 ⌊(n : ℝ)⌋₊, (WeightedBV.orderedDivisor (2 ^ r) a : ℝ) / a :=
    single_le_sum (f := fun a : ℕ => (WeightedBV.orderedDivisor (2 ^ r) a : ℝ) / a)
      (fun a ha => by positivity) hmem
  have hpow : (n.divisors.card : ℝ) ^ r ≤ WeightedBV.orderedDivisor (2 ^ r) n := by
    exact_mod_cast WeightedBV.divisor_pow_le_ordered r hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact hpow.trans ((div_le_iff₀ hn0).mp (hsingle.trans hmean) |>.trans_eq (mul_comm _ _))

theorem divisor_log_moment_loss_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n r : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) (hr : r ≤ sieveDimension ^ 8) :
    (2 : ℝ) ^ r * Real.log (1 + Real.log (n : ℝ)) ≤ Real.log X := by
  let v := Real.log X
  have hv : 1 ≤ v := one_le_log_of_M26_quarter_le hX
  have hX0 := pos_of_M26_quarter_le hX
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn0 := Real.log_nonneg hn1
  have hlogn : Real.log (n : ℝ) ≤ 3 * v := by
    have h := Real.log_le_log hn0 hnX
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hbase : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hpoly : 1 + Real.log (n : ℝ) ≤ (2 + v) ^ 2 := by nlinarith [sq_nonneg v]
  have hlog : Real.log (1 + Real.log (n : ℝ)) ≤ 2 * Real.log (2 + v) := by
    have h := Real.log_le_log hbase hpoly
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hlog0 : 0 ≤ Real.log (1 + Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
  have hK : (2 : ℝ) ^ r ≤ 2 ^ (sieveDimension ^ 8 + 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul := mul_le_mul hK hlog hlog0 (by positivity : (0 : ℝ) ≤ 2 ^ (sieveDimension ^ 8 + 3))
  have hcommon := common_scale_bound hX (C := 0) (by positivity)
  simp only [zero_add] at hcommon
  have heq : (2 : ℝ) ^ (sieveDimension ^ 8 + 3) * (2 * Real.log (2 + v)) =
      2 ^ (sieveDimension ^ 8 + 4) * Real.log (2 + v) := by
    rw [show sieveDimension ^ 8 + 4 = (sieveDimension ^ 8 + 3) + 1 by omega, pow_succ]
    ring
  rw [heq] at hmul
  exact (hmul.trans hcommon).trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1 / 1000 : ℝ) ≤ 1))

theorem divisor_card_le_scale_rpow_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ sieveDimension ^ 8) :
    (n.divisors.card : ℝ) ≤ X ^ (4 / (r : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hτR : (0 : ℝ) < n.divisors.card := by exact_mod_cast hτ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hbase0 : 0 < 1 + Real.log (n : ℝ) := by
    have hnonneg := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  have hlog := Real.log_le_log (pow_pos hτR r) (divisor_power_pointwise r hn)
  rw [Real.log_mul hn0.ne' (pow_ne_zero _ hbase0.ne'), Real.log_pow, Real.log_pow] at hlog
  have hlogn := Real.log_le_log hn0 hnX
  rw [Real.log_pow] at hlogn
  have hloss := divisor_log_moment_loss_M26 hX hn hnX hr
  have hcast : ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by norm_cast
  rw [hcast] at hlog
  apply Real.le_rpow_of_log_le (pos_of_M26_quarter_le hX)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hrR).mpr
  have hh : (r : ℝ) * Real.log (n.divisors.card : ℝ) ≤ 4 * Real.log X := by
    norm_num only [Nat.cast_ofNat] at hlogn
    linarith only [hlog, hlogn, hloss]
  simpa only [div_mul_eq_mul_div, mul_comm] using hh

theorem divisor_card_le_tiny_rpow_M26 {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {n : ℕ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X ^ 3) :
    (n.divisors.card : ℝ) ≤ X ^ (1 / (10 : ℝ) ^ 18) := by
  have hr : 4 * 10 ^ 18 ≤ sieveDimension ^ 8 := by
    have hk : 1000 ≤ sieveDimension := by
      have hgeneric (e : ℕ) (he : 10 ≤ e) : 1000 ≤ 26 * 2 ^ e :=
        (by norm_num : 1000 ≤ 26 * (2 : ℕ) ^ 10).trans
          (Nat.mul_le_mul_left 26 (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) he))
      unfold sieveDimension
      exact hgeneric 16000000 (by decide)
    calc
      4 * 10 ^ 18 ≤ 1000 ^ 8 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hk 8
  convert divisor_card_le_scale_rpow_M26 hX hn hnX (r := 4 * 10 ^ 18) (by norm_num) hr using 1 <;>
    norm_num

end

end Erdos287
