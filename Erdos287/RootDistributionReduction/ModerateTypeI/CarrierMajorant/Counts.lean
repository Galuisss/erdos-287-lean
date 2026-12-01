import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Energy

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset FactorableUpper

attribute [local irreducible] sieveDimension M26

theorem dyadicSlices_Icc_card_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {K : ℕ} (hK : (K : ℝ) ≤ N ^ (2 : ℕ)) :
    ((dyadicSlices (Icc 1 K)).card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  classical
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hNsq : N ≤ N ^ (2 : ℕ) := by nlinarith only [hN1]
  have hs : dyadicSlices (Icc 1 K) ⊆ range (dyadicCount (N ^ (2 : ℕ))) := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (dyadicIndex_lt_count ((show (z : ℝ) ≤ K by exact_mod_cast (mem_Icc.mp hz).2).trans hK))
  have hc : ((dyadicSlices (Icc 1 K)).card : ℝ) ≤ dyadicCount (N ^ (2 : ℕ)) := by
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have hl := dyadicCount_budget_M26 (hN.trans hNsq)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hp := regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20)
  rw [pow_one] at hp
  exact (hc.trans hl).trans ((show 2 * (2 * Real.log N) ≤ 100 * Real.log N by
    have hlog := Real.log_nonneg hN1
    nlinarith only [hlog]).trans hp)

theorem dyadicSlices_Icc_upper_scale_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {K b : ℕ} (hK : (K : ℝ) ≤ N ^ (2 : ℕ)) (hb : b ∈ dyadicSlices (Icc 1 K)) :
    (2 : ℝ) ^ (b + 1) ≤ N ^ (3 : ℕ) := by
  classical
  obtain ⟨z, hz, he⟩ := mem_image.mp hb
  have hz1 := (mem_Icc.mp hz).1
  have hzK := (mem_Icc.mp hz).2
  change Nat.log 2 z = b at he
  have hlo : 2 ^ b ≤ z := by
    rw [← he]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow : (2 : ℝ) ^ (b + 1) ≤ 2 * (K : ℝ) := by
    have ht := Nat.mul_le_mul_right 2 (hlo.trans hzK)
    rw [pow_succ]
    exact_mod_cast (show 2 ^ b * 2 ≤ 2 * K by omega)
  have hN2 : 2 ≤ N := (by norm_num : (2 : ℝ) ≤ 10 ^ 30).trans (encoding_scale_large_M26 hN)
  calc
    _ ≤ 2 * (K : ℝ) := hpow
    _ ≤ 2 * N ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hK (by norm_num)
    _ ≤ N * N ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)
    _ = _ := by ring

theorem gammaWFSplit_lengths_le_square_M26 {N U V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V = N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)) :
    U ≤ N ^ (2 : ℕ) ∧ V ≤ N ^ (2 : ℕ) := by
  have hlevel : N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2) ≤ N ^ (2 : ℕ) := by
    calc
      _ ≤ N ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_lt_of_M26_quarter_le hN).le
        (by norm_num [DispersionExponents.sieveLevel, sieveDelta])
      _ = N ^ (2 : ℕ) := Real.rpow_natCast _ _
  have hprod : U * V ≤ N ^ (2 : ℕ) := by rw [hUV]; exact hlevel
  constructor
  · exact (show U ≤ U * V by nlinarith only [hU, hV]).trans hprod
  · exact (show V ≤ U * V by nlinarith only [hU, hV]).trans hprod

end

end Erdos287.PairPrimeMoment
