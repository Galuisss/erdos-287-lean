module

public import Erdos287.SpectralProbe.ExceptionalBalance
import Mathlib.Tactic

/-! The exact exceptional growth left after the averaged first-column allocation. -/

@[expose] public section

namespace Erdos287.DIAverage

noncomputable section

def averagedLevelGain (L V C : ℝ) : ℝ :=
  max 1 ((C ^ 2 * V / L ^ (31 / 16 : ℝ)) ^ (7 / 64 : ℝ))

lemma averagedLevelGain_nonneg (L V C : ℝ) : 0 ≤ averagedLevelGain L V C :=
  zero_le_one.trans (le_max_left _ _)

lemma averaged_gain_ratio {L l V C P Q Y : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hQ : 0 < Q) (hl : L ≤ l) (hscale : Y ^ 2 * P * Q = C ^ 2 * V * L) :
    Y ^ 2 / ((L ^ (31 / 16 : ℝ) / P) * max 1 (l / Q)) ≤
      C ^ 2 * V / L ^ (31 / 16 : ℝ) := by
  have hpow : 0 < L ^ (31 / 16 : ℝ) := Real.rpow_pos_of_pos hL _
  have hB : L / Q ≤ max 1 (l / Q) :=
    (div_le_div_of_nonneg_right hl hQ.le).trans (le_max_right _ _)
  have hh := div_le_div_of_nonneg_left (sq_nonneg Y)
    (mul_pos (div_pos hpow hP) (div_pos hL hQ))
    (mul_le_mul_of_nonneg_left hB (div_pos hpow hP).le)
  apply hh.trans_eq
  calc
    _ = (Y ^ 2 * P * Q) / (L ^ (31 / 16 : ℝ) * L) := by field_simp
    _ = _ := by rw [hscale]; field_simp

lemma averaged_gain_balance {L l V C P Q Y : ℝ} (hL : 0 < L) (hP : 0 < P)
    (hQ : 0 < Q) (hl : L ≤ l) (hscale : Y ^ 2 * P * Q = C ^ 2 * V * L) :
    (max 1 (Y ^ 2 / ((L ^ (31 / 16 : ℝ) / P) * max 1 (l / Q)))) ^ (7 / 64 : ℝ) ≤
      averagedLevelGain L V C := by
  have hr := averaged_gain_ratio hL hP hQ hl hscale
  apply (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) (max_le_max_left 1 hr)
    (by norm_num : (0 : ℝ) ≤ 7 / 64)).trans
  by_cases h : C ^ 2 * V / L ^ (31 / 16 : ℝ) ≤ 1
  · rw [max_eq_left h, Real.one_rpow]
    exact le_max_left _ _
  · rw [max_eq_right (le_of_not_ge h)]
    exact le_max_right _ _

theorem averaged_exceptional_growth_balance {L l V C P Q Y r : ℝ}
    (hL : 0 < L) (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    (hl : L ≤ l) (hr0 : 0 ≤ r) (hr : r ≤ 7 / 64)
    (hscale : Y ^ 2 * P * Q = C ^ 2 * V * L) :
    Y ^ (2 * r) ≤ averagedLevelGain L V C *
      (L ^ (31 / 16 : ℝ) / P) ^ r * (max 1 (l / Q)) ^ r := by
  apply (SpectralProbe.exceptional_growth_balance hY
    (div_pos (Real.rpow_pos_of_pos hL _) hP)
    (zero_lt_one.trans_le (le_max_left _ _)) hr0 hr).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (averaged_gain_balance hL hP hQ hl hscale) (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

end
end Erdos287.DIAverage
