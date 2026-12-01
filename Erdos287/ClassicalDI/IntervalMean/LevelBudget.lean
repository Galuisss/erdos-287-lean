import Erdos287.ClassicalDI.IntervalMean.SourceLevelExchange

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

open Set SpectralProbe Tests

set_option backward.isDefEq.respectTransparency false

lemma levelWeight_norm_le_one (x : ℝ) : ‖Tests.levelWeight x‖ ≤ 1 := by
  rw [Tests.levelWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Tests.levelWeightReal_bounds x).1]
  exact (Tests.levelWeightReal_bounds x).2

theorem source_level_factor_sum_le {L P : ℝ} (hL : 0 < L) (hP : 0 ≤ P) :
    (∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
      ‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ))) ≤ 27 * (L + P) := by
  classical
  have hpoint (l : ℕ+) :
      ‖Tests.levelWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ)) ≤ 1 + 3 * P / L := by
    have hl : (0 : ℝ) < l := by exact_mod_cast l.pos
    by_cases hw : Tests.levelWeight (Real.log ((l : ℝ) / L)) = 0
    · simp only [hw, norm_zero, zero_mul]
      positivity
    · have hs := (Tests.levelWeight_level_support hL hl hw).1
      have hd : P / (l : ℝ) ≤ 3 * P / L := by
        apply (div_le_div_iff₀ hl hL).mpr
        nlinarith [mul_nonneg hP (by linarith : 0 ≤ 3 * (l : ℝ) - L)]
      calc
        _ ≤ 1 * (1 + P / (l : ℝ)) :=
          mul_le_mul_of_nonneg_right (levelWeight_norm_le_one _) (by positivity)
        _ ≤ _ := by linarith
  have hc : ((positiveLevelRange ⌊9 * L⌋₊).card : ℝ) ≤ 9 * L := by
    rw [positiveLevelRange_card]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ _l ∈ positiveLevelRange ⌊9 * L⌋₊, (1 + 3 * P / L) := Finset.sum_le_sum (fun l _ => hpoint l)
    _ = ((positiveLevelRange ⌊9 * L⌋₊).card : ℝ) * (1 + 3 * P / L) := by simp; ring
    _ ≤ 9 * L * (1 + 3 * P / L) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 9 * L + 27 * P := by field_simp; ring
    _ ≤ _ := by linarith

theorem exchange_level_factor_sum_le {L P Y : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y) :
    (∑ c ∈ sourceExchangeLevels L P Y, (1 + P / (c : ℝ))) ≤
      100000 * (P * Y / L + P) := by
  classical
  let C := P * Y / L
  have hC : 0 < C := div_pos (mul_pos hP hY) hL
  have hc : ((sourceExchangeLevels L P Y).card : ℝ) ≤ 100000 * C := by
    have hh : (sourceExchangeLevels L P Y).card ≤ (positiveLevelRange ⌊100000 * C⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    apply (Nat.cast_le.mpr hh).trans
    rw [positiveLevelRange_card]
    exact Nat.floor_le (by positivity)
  have hpoint (c : ℕ+) (hc : c ∈ sourceExchangeLevels L P Y) : 1 + P / (c : ℝ) ≤ 1 + P / C := by
    have hh := (mem_sourceExchangeLevels L P Y c).mp hc
    exact add_le_add_right (div_le_div_of_nonneg_left hP.le hC hh.1.le) 1
  calc
    _ ≤ ∑ _c ∈ sourceExchangeLevels L P Y, (1 + P / C) := Finset.sum_le_sum hpoint
    _ = ((sourceExchangeLevels L P Y).card : ℝ) * (1 + P / C) := by simp; ring
    _ ≤ (100000 * C) * (1 + P / C) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 100000 * (C + P) := by field_simp

end
end Erdos287.ClassicalDI.IntervalMean
