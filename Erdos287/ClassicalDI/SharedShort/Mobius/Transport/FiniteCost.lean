import Erdos287.ClassicalDI.GammaCount.Finite
import Erdos287.ClassicalDI.SharedShort.Deletion.InnerCutoffs
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusCeilBudget

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset PairPrimeMoment FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

/-- Absolute finite multiplicity of the actual Möbius and common-divisor splits. -/
def splitCost (B D : ℕ) : ℝ :=
  ∑ ell ∈ Icc 1 (B * B), ∑ d ∈ Icc 1 D, (d.divisors.card : ℝ)

theorem splitCost_nonneg (B D : ℕ) : 0 ≤ splitCost B D := by
  unfold splitCost
  positivity

theorem splitCost_le (B D : ℕ) : splitCost B D ≤ (B : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
  have hc : (∑ d ∈ Icc 1 D, (d.divisors.card : ℝ)) ≤ (D : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ d ∈ Icc 1 D, (D : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact_mod_cast (Nat.card_divisors_le_self d).trans (mem_Icc.mp hd).2
      _ = _ := by simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]; ring
  unfold splitCost
  calc
    _ ≤ ∑ ell ∈ Icc 1 (B * B), (D : ℝ) ^ 2 := sum_le_sum fun _ _ => hc
    _ = _ := by simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]; ring

theorem splitCost_cutoff_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (D : ℕ) (hD : D ≤ ⌈Deletion.shortGcdCutoff x⌉₊) :
    splitCost ⌈Deletion.shortGcdCutoff x⌉₊ D ≤ x ^ IntervalMean.v := by
  have hp := sharedShort_ceil_cutoff_power_M26 (Threshold.legacy_quarter_le hx) 1 4
    (by norm_num) (by norm_num)
  simp only [pow_one] at hp
  have hB : (D : ℝ) ≤ ⌈Deletion.shortGcdCutoff x⌉₊ := by exact_mod_cast hD
  calc
    _ ≤ (⌈Deletion.shortGcdCutoff x⌉₊ : ℝ) ^ 2 * (D : ℝ) ^ 2 := splitCost_le _ _
    _ ≤ (⌈Deletion.shortGcdCutoff x⌉₊ : ℝ) ^ 2 * (⌈Deletion.shortGcdCutoff x⌉₊ : ℝ) ^ 2 := by
      gcongr
    _ = (⌈Deletion.shortGcdCutoff x⌉₊ : ℝ) ^ 4 := by ring
    _ ≤ _ := hp

/-- The finite period and positive-gap dyadic partitions each cost only a tiny power. -/
theorem dyadicCount_cube_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    (dyadicCount (x ^ (3 : ℕ)) : ℝ) ≤ x ^ IntervalMean.v := by
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hxx : x ≤ x ^ (3 : ℕ) := le_self_pow₀ hx1 (by decide : (3 : ℕ) ≠ 0)
  have hcount := dyadicCount_budget_M26 ((Threshold.legacy_quarter_le hx).trans hxx)
  rw [Real.log_pow] at hcount
  norm_num only [Nat.cast_ofNat] at hcount
  have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (by norm_num : (1 : ℕ) ≤ 10 ^ 20)
  rw [pow_one] at hp
  exact hcount.trans ((show 2 * ((3 : ℝ) * Real.log x) ≤ 100 * Real.log x by
    have hv := Real.log_nonneg hx1
    nlinarith).trans hp)

/-- Total signed Möbius/gcd/split and two-dyadic multiplicity for the actual finite source. -/
def finiteTransportCost (x : ℝ) (D : ℕ) : ℝ :=
  4 * splitCost ⌈Deletion.shortGcdCutoff x⌉₊ D * (dyadicCount (x ^ (3 : ℕ)) : ℝ) ^ 2

theorem finiteTransportCost_nonneg (x : ℝ) (D : ℕ) : 0 ≤ finiteTransportCost x D := by
  unfold finiteTransportCost
  exact mul_nonneg (mul_nonneg (by norm_num) (splitCost_nonneg _ _)) (sq_nonneg _)

theorem finiteTransportCost_M0 {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (D : ℕ) (hD : D ≤ ⌈Deletion.shortGcdCutoff x⌉₊) :
    finiteTransportCost x D ≤ x ^ (100 * IntervalMean.v) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hcount := dyadicCount_cube_M0 hx
  have hsplit := splitCost_cutoff_M0 hx D hD
  have htwo : (4 : ℝ) ≤ x ^ IntervalMean.v := by
    have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hx) (by norm_num : (1 : ℕ) ≤ 10 ^ 20)
    rw [pow_one] at hp
    have hv := one_le_log_of_M26_quarter_le (Threshold.legacy_quarter_le hx)
    exact (by linarith : (4 : ℝ) ≤ 100 * Real.log x).trans hp
  calc
    _ ≤ x ^ IntervalMean.v * x ^ IntervalMean.v * (x ^ IntervalMean.v) ^ 2 := by
      unfold finiteTransportCost
      gcongr
      exact splitCost_nonneg _ _
    _ = x ^ (4 * IntervalMean.v) := by
      rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [IntervalMean.v])

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
