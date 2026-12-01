import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.LabelMass

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_small_zero_exponent_le (k : ℕ) (hk : 26 ≤ k) :
    (65555 : ℕ) ≤ 2 ^ (k ^ 8) := by
  have h17 : 17 ≤ k ^ 8 :=
    (by omega : 17 ≤ k).trans (Nat.le_self_pow (by decide : (8 : ℕ) ≠ 0) k)
  exact (by norm_num : (65555 : ℕ) ≤ 2 ^ (17 : ℕ)).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) h17)

theorem typeIIShared_small_zero_decay {v : ℝ} (hv : (10 : ℝ) ^ 24 ≤ v) :
    2 * v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v / 8 := by
  have hv0 : 0 ≤ v := by linarith only [hv]
  have hv1 : 1 ≤ v := by linarith only [hv]
  have ha : (16 : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16 ^ 4)
      (show (16 : ℝ) ^ 4 ≤ v by linarith only [hv]) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have he : ((16 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 16 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 16)]
      norm_num
    simpa only [he] using hh
  have hs : (v ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt v := by
    rw [← Real.rpow_mul_natCast hv0, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hm := mul_nonneg (sub_nonneg.mpr ha) (Real.rpow_nonneg hv0 (1 / 4 : ℝ))
  rw [sub_mul, ← pow_two, hs] at hm
  have hp : v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  linarith only [hm, hp]

theorem typeIIShared_small_zero_polylog_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (H : ℕ) (hH : (H : ℝ) ≤ N ^ (3 : ℕ)) :
    60 * (2 + Real.log N) ^ (65552 : ℕ) * (1 + Real.log H) ^ (2 : ℕ) *
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ) - Real.sqrt (Real.log N) / 4) ≤
      Real.exp (-Real.sqrt (Real.log N) / 8) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv := AffineDivisorMean.log_ge_one_e24_of_quarter hN
  have hv' : (10 : ℝ) ^ 24 ≤ Real.log N := by norm_num at hv ⊢; exact hv
  have hv1 : 1 ≤ Real.log N := one_le_log_of_M26_quarter_le hN
  have hN2 : (2 : ℝ) ≤ N := by
    calc
      _ ≤ Real.exp 1 := by have hh := Real.add_one_le_exp (1 : ℝ); norm_num at hh ⊢; exact hh
      _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hv1
      _ = N := Real.exp_log hN0
  let T := ⌊N ^ (3 : ℕ)⌋₊
  have hT : (T : ℝ) ≤ N ^ (3 : ℕ) := Nat.floor_le (by positivity)
  have hNT : N ^ (2 : ℕ) ≤ T := by
    have hm := mul_nonneg (sub_nonneg.mpr hN2) (sq_nonneg N)
    have hn : N ^ (2 : ℕ) ≤ N ^ (3 : ℕ) - 1 := by
      nlinarith only [hN2, hm, sq_nonneg (N - 1)]
    exact hn.trans (Nat.sub_one_lt_floor (N ^ (3 : ℕ))).le
  have hlogT : 2 * Real.log N ≤ Real.log T := by
    have hh := Real.log_le_log (sq_pos_of_pos hN0) hNT
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have h60 : (60 : ℝ) ≤ 1 + Real.log T := by linarith only [hlogT, hv]
  have hX : 2 + Real.log N ≤ 1 + Real.log T := by linarith only [hlogT, hv1]
  have hY : 1 + Real.log H ≤ 1 + Real.log T :=
    add_le_add le_rfl (log_nat_mono (Nat.le_floor hH))
  have hbase : 0 ≤ 1 + Real.log T := by linarith only [h60]
  have hk := typeIIShared_small_zero_exponent_le sieveDimension sieveDimension_ge_26
  have hpoly : 60 * (2 + Real.log N) ^ (65552 : ℕ) * (1 + Real.log H) ^ (2 : ℕ) ≤
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
    calc
      _ ≤ (1 + Real.log T) * (1 + Real.log T) ^ (65552 : ℕ) * (1 + Real.log T) ^ (2 : ℕ) :=
        mul_le_mul
          (mul_le_mul h60 (pow_le_pow_left₀ (by linarith only [hv1]) hX _)
            (by positivity) hbase)
          (pow_le_pow_left₀ (by linarith only [Real.log_natCast_nonneg H]) hY _) (by positivity) (by positivity)
      _ = (1 + Real.log T) ^ (65555 : ℕ) := by rw [← pow_succ', ← pow_add]
      _ ≤ _ := source_divisor_polylog_M26 hN T 65555 hT hk
  calc
    _ ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) *
        Real.exp ((Real.log N) ^ (1 / 1000 : ℝ) - Real.sqrt (Real.log N) / 4) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = Real.exp (2 * (Real.log N) ^ (1 / 1000 : ℝ) - Real.sqrt (Real.log N) / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [typeIIShared_small_zero_decay hv'])

end
end Erdos287.PairPrimeMoment
