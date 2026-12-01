import Erdos287.DIMellin.AveragedPointwise
import Erdos287.DIMellin.Integration

/-! Complete two-frequency averaged-gain bounds for the actual native source. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment MaassPoincare KuznetsovRadial SpectralProbe DIBilinear DIAverage

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_averaged_mellin_bound {U V Cgeo D P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 1 ≤ P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (τ : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (N : ℕ+) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap N.pos R (natCarrier (frequencyWindow P))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R
        (natCarrier (frequencyWindow Q)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)))
    (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (sameSignIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B) ∧
      ‖∫ ξ : ℂ, sameSignIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B ξ‖ ≤
        Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain τ P₀ P)
          (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) := by
  have hP0 := zero_lt_one.trans_le hP
  have hh := integrable_and_norm_integral_le_exp
    (blockCoefficient_nonneg hU hV hP0 hQ (source_window_one hY) hD (fixedSourceCost_nonneg _ _ _)
      (columnEnergy_nonneg Q B) (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _)))
    (continuous_sameSignIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B)
    (sameSign_averaged_pointwise hU hV hD hP hQ hP₀ τ hY B hPL hscale hgapI hgapJ hF hdiv)
  exact ⟨hh.1, hh.2.trans_eq (fixedSourceCost_integrated_coefficient _ _ _ _ _ _ _ _ _ _)⟩

theorem opposite_averaged_mellin_bound {U V Cgeo D P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 1 ≤ P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (τ : ℝ) (hY : 100 * Real.exp 3 ≤ Y) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (N : ℕ+) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap N.pos R (negativeFrequencyWindow P)
        (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (R : ℝ), 1 / 4 ≤ R →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) R
        (natCarrier (frequencyWindow Q))
        (fun _ hn => ne_of_gt (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) _ hn)))
    (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (oppositeIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B) ∧
      ‖∫ ξ : ℂ, oppositeIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B ξ‖ ≤
        Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain τ P₀ P)
          (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) := by
  have hP0 := zero_lt_one.trans_le hP
  have hh := integrable_and_norm_integral_le_exp
    (blockCoefficient_nonneg hU hV hP0 hQ (source_window_one hY) hD (fixedSourceCost_nonneg _ _ _)
      (columnEnergy_nonneg Q B) (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _)))
    (continuous_oppositeIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B)
    (opposite_averaged_pointwise hU hV hD hP hQ hP₀ τ hY B hPL hscale hgapI hgapJ hF hdiv)
  exact ⟨hh.1, hh.2.trans_eq (fixedSourceCost_integrated_coefficient _ _ _ _ _ _ _ _ _ _)⟩

end
end Erdos287.DIMellin
