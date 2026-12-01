import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem typeI_joint_strip_budget_M26 {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {M Y : ℕ}
    (hM : N ^ (1 / 4 : ℝ) ≤ M) (hY : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    N ^ (7 / (10 : ℝ) ^ 18) * ∑ v ∈ Icc 1 (Y / M),
      (2 * typeILongWidth N M + 2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) / v + 4) ≤
      N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hM0 : (0 : ℝ) < M := (Real.rpow_pos_of_pos hN0 _).trans_le hM
  have hMNat : 0 < M := by exact_mod_cast hM0
  have hsmall : N ^ typeISmoothingExponent ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent] : typeISmoothingExponent ≤ 1 / 4)).trans hM
  have hw1 : 1 ≤ typeILongWidth N M := by
    calc
      1 = N ^ typeISmoothingExponent * N ^ (-typeISmoothingExponent) := by
        rw [← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  have h8 : (8 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hlog := typeI_log_interval_budget_M26 hN (Y / M)
    ((show ((Y / M : ℕ) : ℝ) ≤ Y by exact_mod_cast Nat.div_le_self Y M).trans hY)
  have hhar : (∑ v ∈ Icc 1 (Y / M), (v : ℝ)⁻¹) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hh := harmonic_le_one_add_log (Y / M)
    have he : ((harmonic (Y / M) : ℚ) : ℝ) = ∑ v ∈ Icc 1 (Y / M), (v : ℝ)⁻¹ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [he] at hh
    exact hh.trans (by linarith only [hlog, Real.log_natCast_nonneg (Y / M)])
  have hsum : (∑ v ∈ Icc 1 (Y / M),
      (2 * typeILongWidth N M + 2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) / v + 4)) =
      (2 * typeILongWidth N M + 4) * (Y / M : ℕ) +
        2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) * ∑ v ∈ Icc 1 (Y / M), (v : ℝ)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [mul_sum]
    have he (v : ℕ) : 2 * typeILongWidth N M + 2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) * (v : ℝ)⁻¹ + 4 =
        (2 * typeILongWidth N M + 4) + 2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) * (v : ℝ)⁻¹ := by ring
    simp only [he, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [hsum]
  calc
    _ ≤ N ^ (7 / (10 : ℝ) ^ 18) * ((6 * typeILongWidth N M) * ((Y : ℝ) / M) +
        2 * ((Y : ℝ) * N ^ (-typeISmoothingExponent)) * N ^ (1 / (10 : ℝ) ^ 18)) := by
      gcongr
      · linarith only [hw1]
      · exact Nat.cast_div_le
    _ = N ^ (7 / (10 : ℝ) ^ 18) * ((Y : ℝ) * N ^ (-typeISmoothingExponent) *
        (6 + 2 * N ^ (1 / (10 : ℝ) ^ 18))) := by
      unfold typeILongWidth
      field_simp
    _ ≤ N ^ (7 / (10 : ℝ) ^ 18) * ((Y : ℝ) * N ^ (-typeISmoothingExponent) *
        (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18))) := by
      gcongr
      nlinarith only [h8]
    _ ≤ N ^ (7 / (10 : ℝ) ^ 18) * (N ^ (1 + 1 / (10 : ℝ) ^ 18) * N ^ (-typeISmoothingExponent) *
        (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18))) := by gcongr
    _ = N ^ (1 + 10 / (10 : ℝ) ^ 18 - typeISmoothingExponent) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end

end Erdos287.PairPrimeMoment
