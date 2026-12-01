import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.SmallBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

theorem typeIIShared_hb_energy_prefactor_le (k : ℕ) (hk : 26 ≤ k) :
    (65552 * 99 : ℕ) ≤ 2 ^ (k ^ 8) := by
  have h26 : 26 ≤ k ^ 8 := hk.trans (Nat.le_self_pow (by decide : (8 : ℕ) ≠ 0) k)
  exact (by norm_num : (65552 * 99 : ℕ) ≤ 2 ^ (26 : ℕ)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) h26)

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_hb_log_energy_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (100 * Real.log N) ^ (65552 : ℕ) ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  have hN2 : (2 : ℝ) ≤ N := by
    calc
      _ ≤ Real.exp 1 := by have hh := Real.add_one_le_exp (1 : ℝ); norm_num at hh ⊢; exact hh
      _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hv
      _ = N := Real.exp_log hN0
  let T := ⌈N⌉₊
  have hT : (T : ℝ) ≤ N ^ (3 : ℕ) := by
    apply (Nat.ceil_lt_add_one hN0.le).le.trans
    have hm := mul_nonneg (sub_nonneg.mpr hN2) (sq_nonneg N)
    nlinarith only [hN2, hm, sq_nonneg (N - 1)]
  have hlog : Real.log N ≤ Real.log T := Real.log_le_log hN0 (Nat.le_ceil N)
  have hlog100 : Real.log (100 : ℝ) ≤ 99 := by
    simpa only [show (100 : ℝ) - 1 = 99 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
  have hC : Real.log ((100 : ℝ) ^ (65552 : ℕ)) ≤ (2 : ℝ) ^ (sieveDimension ^ 8) := by
    rw [Real.log_pow]
    have hh : (65552 * 99 : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 8) := by
      exact_mod_cast typeIIShared_hb_energy_prefactor_le sieveDimension sieveDimension_ge_26
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hlog100, hh]
  calc
    _ ≤ (100 : ℝ) ^ (65552 : ℕ) * (1 + Real.log T) ^ (65552 : ℕ) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith only [hv] : 0 ≤ 100 * Real.log N)
        (by linarith only [hlog]) _
    _ ≤ _ := source_divisor_prefactor_M26 hN (by positivity) hC T 65552 hT
      ((by decide : (65552 : ℕ) ≤ 65555).trans
        (typeIIShared_small_zero_exponent_le sieveDimension sieveDimension_ge_26))

end
end Erdos287.PairPrimeMoment
