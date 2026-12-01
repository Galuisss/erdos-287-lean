import Erdos287.ClassicalDI.IntervalMean.RecursionArithmetic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Closed uniform contraction at the prescribed real threshold. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] recursionThreshold recursionExponent exchangeDyadicFactor d

theorem logarithmic_budget_le_power {L a : ℝ} (hL : 1 ≤ L) (ha : 0 < a) (ha1 : a ≤ 1) :
    1 + 3 * Real.log (2 * L) ≤ (10 / a) * L ^ a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : 1 ≤ L ^ a := Real.one_le_rpow hL ha.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL0 a)
  rw [Real.log_rpow hL0] at hlog
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h2a := mul_le_mul_of_nonneg_left h2 ha.le
  rw [Real.log_mul (by norm_num) hL0.ne']
  rw [show (10 / a) * L ^ a = (10 * L ^ a) / a by ring]
  apply (le_div_iff₀ ha).mpr
  nlinarith

theorem recursion_log_lower {L : ℝ} (hL : recursionThreshold ≤ L) :
    (10 : ℝ) ^ (49 : ℕ) ≤ Real.log L := by
  have h := Real.log_le_log recursionThreshold_pos hL
  have hR : Real.log recursionThreshold = (recursionExponent : ℝ) * Real.log 2 := by
    unfold recursionThreshold
    rw [Real.log_pow]
  rw [hR] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg recursionExponent)
  norm_num [recursionExponent] at hm h ⊢
  linarith

theorem recursion_constant_power_payment {L : ℝ} (hL : recursionThreshold ≤ L) :
    20 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ) ≤
      L ^ (9 * d ^ (2 : ℕ)) := by
  have hL0 : 0 < L := recursionThreshold_pos.trans_le hL
  have hd := d_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hApow : 0 < exchangeDyadicFactor ^ (5 * d) := Real.rpow_pos_of_pos hA _
  have hlogL := recursion_log_lower hL
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogA : Real.log exchangeDyadicFactor ≤ 17 := by
    unfold exchangeDyadicFactor
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlogd : -Real.log d ≤ (10 : ℝ) ^ (15 : ℕ) := by
    rw [← Real.log_inv]
    have h := Real.log_le_self (by positivity : 0 ≤ d⁻¹)
    norm_num [d] at h ⊢
    exact h
  have h20 : Real.log (20 : ℝ) ≤ 20 := Real.log_le_self (by norm_num)
  have h5d : 0 ≤ 5 * d := by positivity
  have hAprod := mul_le_mul_of_nonneg_left hlogA h5d
  have hAprod_le : 5 * d * Real.log exchangeDyadicFactor ≤ 17 := by
    have ht : 5 * d ≤ 1 := by norm_num [d]
    nlinarith only [hAprod, ht]
  have hsmall : Real.log (20 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ)) ≤
      (10 : ℝ) ^ (16 : ℕ) := by
    rw [Real.log_div (by positivity) (pow_ne_zero _ hd.ne'),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hA _).ne',
      Real.log_mul (by norm_num) exchangeConstant_pos.ne', Real.log_pow,
      Real.log_rpow hA]
    unfold exchangeConstant
    rw [Real.log_exp]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h20, hAprod_le, hlogd]
  apply (Real.log_le_log_iff (by positivity : 0 < 20 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ))
    (Real.rpow_pos_of_pos hL0 _)).mp
  rw [Real.log_rpow hL0]
  have ht : (10 : ℝ) ^ (16 : ℕ) ≤ 9 * d ^ (2 : ℕ) * (10 : ℝ) ^ (49 : ℕ) := by
    norm_num [d]
  exact hsmall.trans (ht.trans (mul_le_mul_of_nonneg_left hlogL (by positivity)))

theorem recursion_contraction {L : ℝ} (hL : recursionThreshold ≤ L) :
    exchangeConstant * (1 + 3 * Real.log (2 * L)) * exchangeDyadicFactor ^ (5 * d) *
      L ^ (-(10 * d ^ (2 : ℕ))) ≤ 1 / 2 := by
  have hbase : (1 : ℝ) ≤ recursionThreshold := by linarith [recursionThreshold_ge_two]
  have hL1 : 1 ≤ L := hbase.trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hd := d_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hApow : 0 < exchangeDyadicFactor ^ (5 * d) := Real.rpow_pos_of_pos hA _
  have ha : 0 < d ^ (2 : ℕ) := pow_pos hd _
  have ha1 : d ^ (2 : ℕ) ≤ 1 := by norm_num [d]
  have hb := logarithmic_budget_le_power hL1 ha ha1
  have hp := recursion_constant_power_payment hL
  have he : L ^ d ^ (2 : ℕ) * L ^ (-(10 * d ^ (2 : ℕ))) = L ^ (-(9 * d ^ (2 : ℕ))) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  calc
    _ ≤ exchangeConstant * ((10 / d ^ (2 : ℕ)) * L ^ (d ^ (2 : ℕ))) *
        exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le) hApow.le)
        (Real.rpow_nonneg hL0.le _)
    _ = (10 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ)) *
        L ^ (-(9 * d ^ (2 : ℕ))) := by
      rw [show exchangeConstant * ((10 / d ^ (2 : ℕ)) * L ^ (d ^ (2 : ℕ))) *
          exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))) =
        (10 * exchangeConstant * exchangeDyadicFactor ^ (5 * d) / d ^ (2 : ℕ)) *
          (L ^ (d ^ (2 : ℕ)) * L ^ (-(10 * d ^ (2 : ℕ)))) by ring, he]
    _ ≤ 1 / 2 := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
      have hh := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      convert hh using 1 <;> ring

end
end Erdos287.ClassicalDI.IntervalMean
