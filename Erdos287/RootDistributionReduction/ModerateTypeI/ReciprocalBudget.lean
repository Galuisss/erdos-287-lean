import Erdos287.RootDistributionReduction.ModerateTypeI.PointBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26
set_option linter.constructorNameAsVariable false

theorem exp_small_log_power_le_tiny_rpow_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  let v := Real.log N
  have hv : (10 : ℝ) ^ 60 ≤ v := log_scale_lower_M26 hN
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 10 ^ 60).trans hv
  have hv1 : 1 ≤ v := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  have hw : (10 : ℝ) ^ 30 ≤ Real.sqrt v := by
    apply (Real.le_sqrt (by positivity) hv0).mpr
    norm_num at hv ⊢
    exact hv
  have hsmall : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hmul := mul_nonneg (sub_nonneg.mpr ((by norm_num : (10 : ℝ) ^ 18 ≤ 10 ^ 30).trans hw))
    (Real.sqrt_nonneg v)
  have hlinear : Real.sqrt v ≤ v / (10 : ℝ) ^ 18 := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 18)).mpr
    nlinarith only [hmul, Real.sq_sqrt hv0]
  rw [Real.rpow_def_of_pos (pos_of_M26_quarter_le hN)]
  apply Real.exp_le_exp.mpr
  simpa only [v, div_eq_mul_inv, mul_comm, one_mul] using hsmall.trans hlinear

theorem bv_log_prefactor_le_tiny_rpow_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {H : ℕ} (hH : H ≤ 3000000000000000000) :
    10000000 * (1 + Real.log N) ^ (5 + 2 ^ (2 * H)) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := one_le_log_of_M26_quarter_le hN
  have hpos : 0 < 10000000 * (1 + Real.log N) ^ (5 + 2 ^ (2 * H)) := by positivity
  have he := Real.exp_le_exp.mpr (WeightedBV.log_weight_prefactor_le hN hH)
  rw [Real.exp_log hpos] at he
  exact he.trans (exp_small_log_power_le_tiny_rpow_M26 hN)

theorem reciprocal_divisor_totient_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {H : ℕ} (hH : H + 1 ≤ 3000000000000000000)
    (Q : ℕ) (hQN : (Q : ℝ) ≤ N) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) ^ H / q.totient) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := one_le_log_of_M26_quarter_le hN
  have hN0 := pos_of_M26_quarter_le hN
  by_cases hQ : Q = 0
  · subst Q
    simp only [Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), sum_empty]
    positivity
  have hlogQ : Real.log Q ≤ Real.log N := Real.log_le_log
    (by exact_mod_cast Nat.pos_of_ne_zero hQ) hQN
  calc
    _ ≤ (1 + Real.log Q) ^ (2 ^ (H + 1)) := WeightedBV.sum_divisor_pow_div_totient_le H Q
    _ ≤ (1 + Real.log N) ^ (2 ^ (H + 1)) := pow_le_pow_left₀
      (by have hh := Real.log_natCast_nonneg Q; linarith only [hh]) (by linarith only [hlogQ]) _
    _ ≤ (1 + Real.log N) ^ (5 + 2 ^ (2 * (H + 1))) := by
      apply pow_le_pow_right₀ (by linarith only [hv])
      exact (Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) (by omega : H + 1 ≤ 2 * (H + 1))).trans
        (Nat.le_add_left _ _)
    _ ≤ 10000000 * (1 + Real.log N) ^ (5 + 2 ^ (2 * (H + 1))) := by
      apply le_mul_of_one_le_left (by positivity)
      norm_num
    _ ≤ _ := bv_log_prefactor_le_tiny_rpow_M26 hN hH

end

end Erdos287.PairPrimeMoment
