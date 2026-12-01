import Erdos287.PairPrimeMoment.Scales

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem fixed_scale_tiny_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension ≤
      N ^ (1 / (10 : ℝ) ^ 18) := by
  let B : ℝ := 10 ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension
  let v := Real.log N
  have hN0 := pos_of_M26_quarter_le hN
  have hv := log_scale_lower_M26 hN
  have hv1 : 1 ≤ v := one_le_log_of_M26_quarter_le hN
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hB1 : 1 ≤ B := by
    dsimp [B]
    calc
      (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> first | exact hD1 | exact hW1 | exact hk1 | norm_num
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlog2 : 0 ≤ Real.log (2 + v) := Real.log_nonneg (by linarith)
  have hC : 1 ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  have hcommon := common_scale_bound hN (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD)
  change (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (Real.log B + Real.log (2 + v)) ≤ v ^ (1 / 1000 : ℝ) at hcommon
  have hb : Real.log B ≤ v ^ (1 / 1000 : ℝ) := by
    have hp := mul_nonneg (sub_nonneg.mpr hC) (add_nonneg hlogB hlog2)
    nlinarith only [hcommon, hp, hlog2]
  have hsqrt : (10 : ℝ) ^ 18 ≤ Real.sqrt v := by
    have hpow : ((10 : ℝ) ^ 18) ^ 2 ≤ v := by dsimp [v]; norm_num at hv ⊢; linarith only [hv]
    have hh := Real.sqrt_le_sqrt hpow
    norm_num at hh
    norm_num
    exact hh
  have hroot : v ^ (1 / 1000 : ℝ) ≤ v / (10 : ℝ) ^ 18 := by
    have hl : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    have hp := mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hsqrt)
    have hs := Real.sq_sqrt (show 0 ≤ v by linarith)
    nlinarith only [hl, hp, hs]
  apply Real.le_rpow_of_log_le hN0
  exact (hb.trans hroot).trans_eq (by dsimp [v]; ring)

end

end Erdos287.PairPrimeMoment
