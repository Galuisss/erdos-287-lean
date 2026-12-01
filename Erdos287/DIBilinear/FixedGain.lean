module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The exact five-parameter fixed-level exceptional gain. -/

@[expose] public section

namespace Erdos287.DIBilinear

noncomputable def fixedLevelGain (U C : ℝ) : ℝ := max 1 ((C ^ 2 / U) ^ (7 / 64 : ℝ))

lemma fixedLevelGain_nonneg (U C : ℝ) : 0 ≤ fixedLevelGain U C :=
  le_trans zero_le_one (le_max_left _ _)

lemma fixed_gain_ratio {u v U V C P Q Y : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hu : U ≤ u) (hv : V ≤ v) (hscale : Y ^ 2 * P * Q = C ^ 2 * V ^ 2 * U) :
    Y ^ 2 * P * Q / (u * v) ^ 2 ≤ C ^ 2 / U := by
  have hu0 := hU.trans_le hu
  have hv0 := hV.trans_le hv
  have huv : U * V ≤ u * v := mul_le_mul hu hv hV.le hu0.le
  have hsq := pow_le_pow_left₀ (mul_pos hU hV).le huv 2
  apply (div_le_div_iff₀ (sq_pos_of_pos (mul_pos hu0 hv0)) hU).mpr
  rw [hscale]
  convert mul_le_mul_of_nonneg_left hsq (sq_nonneg C) using 1 <;> ring

theorem fixed_gain_balance {u v U V C P Q Y : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hu : U ≤ u) (hv : V ≤ v) (hscale : Y ^ 2 * P * Q = C ^ 2 * V ^ 2 * U) :
    (max 1 (Y ^ 2 * P * Q / (u * v) ^ 2)) ^ (7 / 64 : ℝ) ≤ fixedLevelGain U C := by
  have hr := fixed_gain_ratio hU hV hu hv hscale
  apply (Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hr)
    (by norm_num : (0 : ℝ) ≤ 7 / 64)).trans
  by_cases h : C ^ 2 / U ≤ 1
  · rw [max_eq_left h, Real.one_rpow]
    exact le_max_left _ _
  · rw [max_eq_right (le_of_not_ge h)]
    exact le_max_right _ _

end Erdos287.DIBilinear
