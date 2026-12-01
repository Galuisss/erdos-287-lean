import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.SourceSets
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusCeilBudget

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem gcdBound_power_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {d : ℕ} (hd : d ≤ gcdBound x) : (d : ℝ) ≤ x ^ IntervalMean.v := by
  have hw : 0 ≤ Deletion.shortGcdCutoff x := by unfold Deletion.shortGcdCutoff; positivity
  have hfloor : (d : ℝ) ≤ Deletion.shortGcdCutoff x :=
    (show (d : ℝ) ≤ ⌊Deletion.shortGcdCutoff x⌋₊ by exact_mod_cast hd).trans (Nat.floor_le hw)
  exact hfloor.trans (by simpa only [pow_one] using shortGcdCutoff_power_M0 hx 1 (by norm_num))

theorem mobiusBound_power_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    {ell : ℕ} (hell : ell ≤ cutoffBound x * cutoffBound x) : (ell : ℝ) ≤ x ^ IntervalMean.v := by
  have hpow := sharedShort_ceil_cutoff_power_M26 (Threshold.legacy_quarter_le hx) 1 2
    (by norm_num) (by norm_num)
  simp only [pow_one] at hpow
  exact (show (ell : ℝ) ≤ (⌈Deletion.shortGcdCutoff x⌉₊ : ℝ) ^ 2 by
    exact_mod_cast (show ell ≤ cutoffBound x ^ 2 by simpa only [pow_two] using hell)).trans hpow

/-- The actual reduced carrier keeps the native V window after the genuine gcd split. -/
theorem reducedScale_native_window_M0 {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (V d : ℕ) (hVlo : Real.exp (Real.log N / 15) ≤ V)
    (hVhi : (V : ℝ) ≤ Real.exp (Real.log N / 3)) (hd : d ∈ Icc 1 (gcdBound x)) :
    x ^ (1 / 25 : ℝ) ≤ sharedCommonReducedScale V d ∧
      (sharedCommonReducedScale V d : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx := hN.trans hNx
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hdx := gcdBound_power_M0 hx (mem_Icc.mp hd).2
  have he (r : ℝ) : Real.exp (Real.log N / r) = N ^ (1 / r) := by
    rw [Real.rpow_def_of_pos hN0]
    congr 1
    ring
  have hVlower : x ^ (1 / 20 : ℝ) ≤ (V : ℝ) := by
    calc
      _ ≤ (N ^ (1 + 2 * IntervalMean.v)) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow hx0.le hxN (by norm_num)
      _ = N ^ ((1 + 2 * IntervalMean.v) * (1 / 20 : ℝ)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ N ^ (1 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])
      _ ≤ _ := by simpa only [he] using hVlo
  constructor
  · apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hx0 IntervalMean.v)).mp
    calc
      _ = x ^ ((1 / 25 : ℝ) + IntervalMean.v) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.v])
      _ ≤ (V : ℝ) := hVlower
      _ ≤ (d : ℝ) * sharedCommonReducedScale V d := (sharedCommonReducedScale_mul_bounds V d (mem_Icc.mp hd).1).1
      _ ≤ (sharedCommonReducedScale V d : ℝ) * x ^ IntervalMean.v := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdx (Nat.cast_nonneg (sharedCommonReducedScale V d))
  · calc
      _ ≤ (V : ℝ) := by exact_mod_cast sharedCommonReducedScale_le V d (mem_Icc.mp hd).1
      _ ≤ N ^ (1 / 3 : ℝ) := by simpa only [he] using hVhi
      _ ≤ _ := Real.rpow_le_rpow hN0.le hNx (by norm_num)

/-- The original short separation survives the actual cutoff gcd dilation. -/
theorem reducedScale_gap_pos_M0 {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (hxN : x ≤ N ^ (1 + 2 * IntervalMean.v))
    (V S d : ℕ) (hS : 0 < S)
    (hsep : (S : ℝ) ≤ (V : ℝ) * N ^ (-(1 / (2 * (10 : ℝ) ^ 10))))
    (hd : d ∈ Icc 1 (gcdBound x)) : 0 < sharedCommonReducedScale V d / S := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hx0 := Threshold.pos_of_quarter_le (hN.trans hNx)
  have hdx := gcdBound_power_M0 (hN.trans hNx) (mem_Icc.mp hd).2
  have hdn : (d : ℝ) ≤ N ^ (2 * IntervalMean.v) := by
    calc
      _ ≤ x ^ IntervalMean.v := hdx
      _ ≤ (N ^ (1 + 2 * IntervalMean.v)) ^ IntervalMean.v := Real.rpow_le_rpow hx0.le hxN (by norm_num [IntervalMean.v])
      _ = N ^ ((1 + 2 * IntervalMean.v) * IntervalMean.v) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])
  have hsd : (S : ℝ) * d ≤ V := by
    calc
      _ ≤ ((V : ℝ) * N ^ (-(1 / (2 * (10 : ℝ) ^ 10)))) * N ^ (2 * IntervalMean.v) :=
        mul_le_mul hsep hdn (Nat.cast_nonneg _) (by positivity)
      _ = (V : ℝ) * N ^ (-(1 / (2 * (10 : ℝ) ^ 10)) + 2 * IntervalMean.v) := by rw [mul_assoc, ← Real.rpow_add hN0]
      _ ≤ (V : ℝ) * N ^ (0 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [IntervalMean.v])) (Nat.cast_nonneg _)
      _ = _ := by rw [Real.rpow_zero, mul_one]
  have hn : S ≤ sharedCommonReducedScale V d := by
    have hh : (S : ℝ) ≤ (V : ℝ) / d :=
      (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast (mem_Icc.mp hd).1)).mpr hsd
    exact_mod_cast hh.trans (Nat.le_ceil ((V : ℝ) / d))
  exact Nat.div_pos hn hS

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
