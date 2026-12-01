import Erdos287.ClassicalDI.Threshold.Basic
import Erdos287.ClassicalDI.IntervalMean.Constants

/-! Numerical payments for the fixed interval-average induction constants. -/

namespace Erdos287.ClassicalDI.Threshold

open ClassicalDI.IntervalMean

theorem log_initialConstantMajorant : Real.log initialConstantMajorant =
    (2 : ℝ) ^ initialExponent * Real.log 2 := by
  unfold initialConstantMajorant
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

theorem log_averageConstant : Real.log averageConstant =
    (2 : ℝ) ^ averageExponent * Real.log 2 := by
  unfold averageConstant
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

theorem initialConstant_lt_majorant : initialConstant < initialConstantMajorant := by
  have hvp := ClassicalDI.IntervalMean.v_pos
  let R : ℝ := (2 : ℝ) ^ (1 / v + 1)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by dsimp [v]; positivity)
  have hR0 : 0 ≤ R := by linarith
  have hlog₁ : Real.log ((10 : ℝ) ^ 8 / v) ≤ (10 : ℝ) ^ 26 := by
    have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ 10 ^ 8 / v)
    norm_num [v] at h ⊢
    exact h
  have hlog₂ : Real.log (2 / v) ≤ (2 : ℝ) ^ 105 := by
    have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 / v)
    norm_num [v] at h ⊢
    linarith
  have hfirst : (10 : ℝ) ^ 9 + 20 * Real.log ((10 : ℝ) ^ 8 / v) ≤ (2 : ℝ) ^ 105 := by
    norm_num at hlog₁ ⊢
    linarith
  have heq : Real.log initialConstant = (10 : ℝ) ^ 9 +
      20 * Real.log ((10 : ℝ) ^ 8 / v) + R * Real.log (2 / v) := by
    unfold initialConstant
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_rpow (by positivity : (0 : ℝ) < 2 / v)]
    rfl
  have hbound : Real.log initialConstant ≤ (2 : ℝ) ^ ((10 : ℝ) ^ 18 + 107) := by
    have hm := mul_le_mul_of_nonneg_left hlog₂ hR0
    have hb := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ 2 ^ 105)
    have hle : Real.log initialConstant ≤ 2 * (2 : ℝ) ^ 105 * R := by
      rw [heq]
      nlinarith only [hfirst, hm, hb]
    apply hle.trans_eq
    calc
      2 * (2 : ℝ) ^ 105 * R = (2 : ℝ) ^ (106 : ℕ) * R := by norm_num
      _ = (2 : ℝ) ^ ((106 : ℕ) : ℝ) * (2 : ℝ) ^ (1 / v + 1) := by
        rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((106 : ℝ) + (1 / v + 1)) :=
        (Real.rpow_add (by norm_num) _ _).symm
      _ = _ := by congr 1; norm_num [v]
  have hstrict : (2 : ℝ) ^ ((10 : ℝ) ^ 18 + 107) <
      (2 : ℝ) ^ ((initialExponent : ℝ) - 1) := by
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [initialExponent])
  have hhalf : (2 : ℝ) ^ ((initialExponent : ℝ) - 1) ≤
      (2 : ℝ) ^ initialExponent * Real.log 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 ^ initialExponent)
    linarith
  apply (Real.log_lt_log_iff initialConstant_pos (by unfold initialConstantMajorant; positivity)).mp
  rw [log_initialConstantMajorant]
  exact (hbound.trans_lt hstrict).trans_le hhalf

theorem initial_recursion_base_payment :
    10 * initialConstant * recursionThreshold ^ 4 ≤ averageConstant / 2 := by
  have hAp : 0 < initialConstantMajorant := by
    unfold initialConstantMajorant
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hRp := recursionThreshold_pos
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h20 : Real.log (20 : ℝ) ≤ 5 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) ≤ 2 ^ 5)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hsmall : (5 : ℝ) + 4 * recursionExponent ≤ (2 : ℝ) ^ initialExponent := by
    calc
      _ ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num [recursionExponent]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent])
  have hcoeff : (5 : ℝ) + (2 : ℝ) ^ initialExponent + 4 * recursionExponent ≤
      (2 : ℝ) ^ averageExponent := by
    calc
      _ ≤ (2 : ℝ) ^ initialExponent * 2 := by linarith only [hsmall]
      _ = (2 : ℝ) ^ (initialExponent + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num [initialExponent, averageExponent])
  have hbound : 20 * initialConstantMajorant * recursionThreshold ^ 4 ≤ averageConstant := by
    apply (Real.log_le_log_iff (by unfold initialConstantMajorant; positivity)
      averageConstant_pos).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, log_initialConstantMajorant, log_averageConstant]
    have hlogR : Real.log recursionThreshold = (recursionExponent : ℝ) * Real.log 2 := by
      unfold recursionThreshold
      rw [Real.log_pow]
    rw [hlogR]
    have hm := mul_le_mul_of_nonneg_right hcoeff hlog2
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h20, hm]
  have hA := mul_le_mul_of_nonneg_right (le_of_lt initialConstant_lt_majorant)
    (by positivity : (0 : ℝ) ≤ 20 * recursionThreshold ^ 4)
  nlinarith only [hbound, hA]

theorem initial_high_P_payment : 6 * initialConstant ≤ averageConstant / 2 := by
  have hR : 1 ≤ recursionThreshold := by unfold recursionThreshold; exact one_le_pow₀ (by norm_num)
  have hR4 : 1 ≤ recursionThreshold ^ 4 := one_le_pow₀ hR
  have hm := mul_le_mul_of_nonneg_left hR4 (by linarith [initialConstant_pos] : (0 : ℝ) ≤ 10 * initialConstant)
  linarith [initial_recursion_base_payment, initialConstant_pos]

theorem log_averageConstant_ge : (10 : ℝ) ^ 25 ≤ Real.log averageConstant := by
  rw [log_averageConstant]
  have hp : (2 : ℝ) * 10 ^ 25 ≤ (2 : ℝ) ^ averageExponent :=
    (by norm_num : (2 : ℝ) * 10 ^ 25 ≤ 2 ^ 100).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num [averageExponent]))
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 ^ averageExponent)
  nlinarith only [hp, hm]

theorem exchange_additive_payment : 10 * exchangeConstant / d ≤ averageConstant / 2 := by
  have hEp := exchangeConstant_pos
  have hdp := d_pos
  have hlog : Real.log (20 * exchangeConstant / d) ≤ (10 : ℝ) ^ 25 := by
    rw [Real.log_div (by positivity) (ne_of_gt d_pos),
      Real.log_mul (by norm_num) (ne_of_gt exchangeConstant_pos)]
    unfold exchangeConstant
    rw [Real.log_exp]
    have h20 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 20)
    have hd : -Real.log d ≤ (10 : ℝ) ^ 15 := by
      rw [← Real.log_inv]
      have h := Real.log_le_self (by positivity : (0 : ℝ) ≤ d⁻¹)
      norm_num [d] at h ⊢
      exact h
    norm_num at h20 hd ⊢
    linarith
  have hb : 20 * exchangeConstant / d ≤ averageConstant :=
    (Real.log_le_log_iff (by positivity) averageConstant_pos).mp (hlog.trans log_averageConstant_ge)
  have heq : 20 * exchangeConstant / d = 2 * (10 * exchangeConstant / d) := by ring
  rw [heq] at hb
  linarith

end Erdos287.ClassicalDI.Threshold
