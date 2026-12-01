import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.Reindex
import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Counts

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem gammaWFSplit_common_divisor_cutoff_M26 {N U V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    ⌊U⌋₊ * ⌊V⌋₊ ≤ ⌊N ^ (3 / 10 : ℝ)⌋₊ ^ 2 ∧
      (⌊N ^ (3 / 10 : ℝ)⌋₊ : ℝ) ≤ N ^ (3 / 5 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have h4 : (4 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  have hX4 : (4 : ℝ) ≤ N ^ (3 / 10 : ℝ) := h4.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hf : N ^ (3 / 10 : ℝ) / 2 ≤ (⌊N ^ (3 / 10 : ℝ)⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one (N ^ (3 / 10 : ℝ))
    linarith only [hh, hX4]
  have hpow : (N ^ (3 / 10 : ℝ)) ^ 2 = N ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    norm_num
  have hflow := pow_le_pow_left₀ (by positivity : 0 ≤ N ^ (3 / 10 : ℝ) / 2) hf 2
  rw [div_pow, hpow] at hflow
  norm_num at hflow
  have hgap : (4 : ℝ) ≤ N ^ (3 / 5 - (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) := h4.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DispersionExponents.sieveLevel, sieveDelta]))
  have hl : 4 * N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) ≤ N ^ (3 / 5 : ℝ) := by
    calc
      _ ≤ N ^ (3 / 5 - (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) *
          N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hc : ((⌊U⌋₊ * ⌊V⌋₊ : ℕ) : ℝ) ≤ N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) := by
    rw [Nat.cast_mul, ← hUV]
    exact mul_le_mul (Nat.floor_le (by linarith only [hU])) (Nat.floor_le (by linarith only [hV]))
      (Nat.cast_nonneg _) (by linarith only [hU])
  constructor
  · have hh : ((⌊U⌋₊ * ⌊V⌋₊ : ℕ) : ℝ) ≤ (⌊N ^ (3 / 10 : ℝ)⌋₊ : ℝ) ^ 2 := by
      nlinarith only [hc, hl, hflow]
    exact_mod_cast hh
  · exact (Nat.floor_le (Real.rpow_nonneg hN0.le _)).trans
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))

end

end Erdos287.PairPrimeMoment
