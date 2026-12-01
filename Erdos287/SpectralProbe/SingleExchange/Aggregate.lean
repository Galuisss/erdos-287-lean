import Erdos287.SpectralProbe.ExchangeBudget.Final

namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter BesselTransform ExchangeBudget
open scoped Topology

set_option backward.isDefEq.respectTransparency false

lemma weighted_source_norm_le {L P B : ℝ} (hL : 0 < L) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (F : ℕ+ → ℂ) (hF : ∀ l, ‖F l‖ ≤ B * (1 + P / (l : ℝ))) :
    ‖∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, levelLogWeight (Real.log ((l : ℝ) / L)) * F l‖ ≤
      B * (27 * (L + P)) := by
  classical
  calc
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊, ‖levelLogWeight (Real.log ((l : ℝ) / L)) * F l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        B * (‖levelLogWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ))) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hF l) (norm_nonneg _)).trans_eq (by ring)
    _ = B * ∑ l ∈ positiveLevelRange ⌊9 * L⌋₊,
        ‖levelLogWeight (Real.log ((l : ℝ) / L))‖ * (1 + P / (l : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (source_level_factor_sum_le hL hP) hB

lemma weighted_exchange_norm_le {L P Y B : ℝ} (hL : 0 < L) (hP : 0 < P) (hY : 0 < Y)
    (hB : 0 ≤ B) (s : ℝ) (F : ℕ+ → ℂ) (hF : ∀ c, ‖F c‖ ≤ B * (1 + P / (c : ℝ))) :
    ‖levelFourierDensity s * ∑ c ∈ sourceExchangeLevels L P Y, levelMellinPhase Y L c s * F c‖ ≤
      ‖levelFourierDensity s‖ * (B * (100000 * (P * Y / L + P))) := by
  classical
  rw [norm_mul]
  calc
    _ ≤ ‖levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y, ‖levelMellinPhase Y L c s * F c‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖levelFourierDensity s‖ * ∑ c ∈ sourceExchangeLevels L P Y, B * (1 + P / (c : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro c hc
      simpa only [norm_mul, levelMellinPhase_norm, one_mul] using hF c
    _ = ‖levelFourierDensity s‖ * (B * ∑ c ∈ sourceExchangeLevels L P Y, (1 + P / (c : ℝ))) := by simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exchange_level_factor_sum_le hL hP hY) hB) (norm_nonneg _)

end
end Erdos287.SpectralProbe.SingleExchange
