import Erdos287.DivisorPointwise
import Erdos287.ClassicalDI.IntervalMean.Constants

/-! An explicit small-power divisor bound produced by the ordered-divisor moment. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

theorem log_one_add_le_scaled {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    q * Real.log (1 + t) ≤ t + q * Real.log q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < (1 + t) / q := div_pos (by linarith) hq0
  have h := Real.log_le_sub_one_of_pos hp
  rw [Real.log_div (by linarith : 1 + t ≠ 0) hq0.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hq0.le
  have he : q * ((1 + t) / q - 1) = 1 + t - q := by field_simp
  rw [he] at hm
  nlinarith

theorem divisor_card_explicit (r : ℕ) (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ r) * (n : ℝ) ^ (2 / (r : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hτ : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hτ0 : (0 : ℝ) < n.divisors.card := by exact_mod_cast hτ
  have hpow := Erdos287.divisor_power_pointwise r hn
  have hlog := Real.log_le_log (pow_pos hτ0 r) hpow
  rw [Real.log_pow, Real.log_mul hn0.ne' (pow_pos (by linarith : 0 < 1 + Real.log (n : ℝ)) _).ne',
    Real.log_pow] at hlog
  push_cast at hlog
  have hq : 1 ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have haux := log_one_add_le_scaled hq ht
  rw [Real.log_pow] at haux
  have hb : Real.log (n.divisors.card : ℝ) ≤
      ((2 : ℝ) ^ r) * Real.log 2 + (2 / (r : ℝ)) * Real.log n := by
    apply (mul_le_mul_iff_left₀ hr0).mp
    have he : (((2 : ℝ) ^ r) * Real.log 2 + (2 / (r : ℝ)) * Real.log n) * (r : ℝ) =
        (r : ℝ) * ((2 : ℝ) ^ r) * Real.log 2 + 2 * Real.log n := by field_simp
    rw [he]
    nlinarith [haux]
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_log hτ0, Real.exp_add] at he
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn0]
  convert he using 1 <;> congr 1 <;> ring

def divisorOrder : ℕ := 10 ^ 18
def divisorConstant : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ divisorOrder)

attribute [local irreducible] divisorOrder divisorConstant

theorem divisorOrder_pos : 0 < divisorOrder := by unfold divisorOrder; positivity

theorem divisor_card_small_power {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤ divisorConstant * (n : ℝ) ^ (2 * v) := by
  have h := divisor_card_explicit divisorOrder divisorOrder_pos hn
  have he : 2 / (divisorOrder : ℝ) = 2 * v := by unfold divisorOrder v; norm_num
  unfold divisorConstant
  simpa only [he] using h

end
end Erdos287.ClassicalDI.IntervalMean
