import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem sharedShort_ceil_power_le {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    (⌈x⌉₊ : ℝ) ^ k ≤ x ^ (2 * k) := by
  have hceil : (⌈x⌉₊ : ℝ) ≤ x ^ 2 := by
    have he := Nat.ceil_lt_add_one (show 0 ≤ x by linarith only [hx])
    nlinarith only [he, hx]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil k).trans_eq (pow_mul x 2 k).symm

theorem sharedShort_small_cutoff_two_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    2 ≤ Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) := by
  have hv := one_le_log_of_M26_quarter_le hN
  have hr : 1 ≤ (Real.log N) ^ (1 / 4 : ℝ) := Real.one_le_rpow hv (by norm_num)
  exact (show (2 : ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1 : ℝ)]).trans
    (Real.exp_le_exp.mpr hr)

theorem sharedShort_ceil_cutoff_power_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (j k : ℕ) (hj : 0 < j) (hjk : j * (2 * k) ≤ 1000000) :
    (⌈(Real.exp ((Real.log N) ^ (1 / 4 : ℝ))) ^ j⌉₊ : ℝ) ^ k ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  let W := Real.exp ((Real.log N) ^ (1 / 4 : ℝ))
  have hW : 2 ≤ W := sharedShort_small_cutoff_two_M26 hN
  have hjW : 2 ≤ W ^ j := hW.trans (le_self_pow₀ (by linarith only [hW]) hj.ne')
  calc
    _ ≤ (W ^ j) ^ (2 * k) := sharedShort_ceil_power_le hjW k
    _ = W ^ (j * (2 * k)) := (pow_mul W j (2 * k)).symm
    _ ≤ _ := sharedShort_small_gcd_cutoff_power_M26 hN _ hjk

theorem sharedShort_ceil_mobius_label_bound_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (j ℓ : ℕ) (hj : 0 < j) (hjcap : j * 4 ≤ 1000000)
    (hℓ : ℓ ≤ ⌈(Real.exp ((Real.log N) ^ (1 / 4 : ℝ))) ^ j⌉₊ ^ 2) :
    (ℓ : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  exact (show (ℓ : ℝ) ≤ (⌈(Real.exp ((Real.log N) ^ (1 / 4 : ℝ))) ^ j⌉₊ : ℝ) ^ 2 by
    exact_mod_cast hℓ).trans (sharedShort_ceil_cutoff_power_M26 hN j 2 hj hjcap)

theorem sharedShort_region_cutoff_le_M26 {N x : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hx : 1 ≤ x) (hxN : x ≤ N ^ (3 : ℕ)) :
    Real.exp ((Real.log x) ^ (1 / 4 : ℝ)) ≤
      (Real.exp ((Real.log N) ^ (1 / 4 : ℝ))) ^ 4 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv : 0 ≤ Real.log N := le_trans (by norm_num) (one_le_log_of_M26_quarter_le hN)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog := Real.log_le_log hx0 hxN
  rw [Real.log_pow] at hlog
  have hthree : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hr : (Real.log x) ^ (1 / 4 : ℝ) ≤ 4 * (Real.log N) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ ((3 : ℝ) * Real.log N) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg hx) hlog (by norm_num)
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.log N) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) hv
      _ ≤ 4 * (Real.log N) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (hthree.trans (by norm_num)) (Real.rpow_nonneg hv _)
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hr

end
end Erdos287.PairPrimeMoment
