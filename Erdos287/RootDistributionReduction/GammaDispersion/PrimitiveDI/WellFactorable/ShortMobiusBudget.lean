import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LcmEnergyM26

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem sharedShort_small_gcd_cutoff_power_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (k : ℕ) (hk : k ≤ 1000000) :
    (Real.exp ((Real.log N) ^ (1 / 4 : ℝ))) ^ k ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := log_scale_lower_M26 hN
  have hv0 : 0 ≤ Real.log N := (by positivity : (0 : ℝ) ≤ 10 ^ 60).trans hv
  have hv1 : 1 ≤ Real.log N := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  have hsqrt : (10 : ℝ) ^ 30 ≤ Real.sqrt (Real.log N) := by
    apply (Real.le_sqrt (by positivity) hv0).mpr
    norm_num at hv ⊢
    exact hv
  have hroot : (Real.log N) ^ (1 / 4 : ℝ) ≤ Real.sqrt (Real.log N) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hkR : (k : ℝ) ≤ 1000000 := by exact_mod_cast hk
  have hks : (k : ℝ) * (10 : ℝ) ^ 18 ≤ Real.sqrt (Real.log N) := by
    calc
      _ ≤ 1000000 * (10 : ℝ) ^ 18 := mul_le_mul_of_nonneg_right hkR (by positivity)
      _ ≤ (10 : ℝ) ^ 30 := by norm_num
      _ ≤ _ := hsqrt
  have hmul := mul_nonneg (sub_nonneg.mpr hks) (Real.sqrt_nonneg (Real.log N))
  have hroot' := mul_le_mul_of_nonneg_left hroot
    (show (0 : ℝ) ≤ (k : ℝ) * (10 : ℝ) ^ 18 by positivity)
  have hlinear : ((k : ℝ) * (Real.log N) ^ (1 / 4 : ℝ)) * (10 : ℝ) ^ 18 ≤ Real.log N := by
    nlinarith only [hmul, Real.sq_sqrt hv0, hroot']
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (pos_of_M26_quarter_le hN)]
  apply Real.exp_le_exp.mpr
  have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 18)).mpr hlinear
  simpa only [div_eq_mul_inv, one_div, one_mul] using hh

theorem sharedShort_small_gcd_cutoff_square_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (Real.exp ((Real.log N) ^ (1 / 4 : ℝ))) ^ 2 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  sharedShort_small_gcd_cutoff_power_M26 hN 2 (by norm_num)

theorem sharedShort_mobius_label_bound_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (ℓ : ℕ)
    (hℓ : ℓ ≤ ⌊Real.exp ((Real.log N) ^ (1 / 4 : ℝ))⌋₊ ^ 2) :
    (ℓ : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hfloor : (⌊Real.exp ((Real.log N) ^ (1 / 4 : ℝ))⌋₊ : ℝ) ≤
      Real.exp ((Real.log N) ^ (1 / 4 : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
  exact (show (ℓ : ℝ) ≤ ((⌊Real.exp ((Real.log N) ^ (1 / 4 : ℝ))⌋₊ : ℝ) ^ 2) by exact_mod_cast hℓ).trans
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2).trans (sharedShort_small_gcd_cutoff_square_M26 hN))

end

end Erdos287.PairPrimeMoment
