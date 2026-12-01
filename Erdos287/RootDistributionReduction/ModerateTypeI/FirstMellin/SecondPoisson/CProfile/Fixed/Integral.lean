import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Fixed.Pointwise
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Integral

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSign_fixed_mellin_bound {U V Cgeo D C P Q P₀ Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow P)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) :
    Integrable (typeISecondCSameSignIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCSameSignIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 P₀ P)
          (columnEnergy Q B) (fixedLevelGain U Cgeo) := by
  have hh := integrable_and_norm_integral_le_exp
    (blockCoefficient_nonneg hU hV hP hQ (typeISecondCSource_window_one hY) hD
      (fixedSourceCost_nonneg _ _ _) (columnEnergy_nonneg Q B) (fixedLevelGain_nonneg _ _))
    (typeISecondCSameSignIntegrand_continuous hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B)
    (typeISecondCSameSign_fixed_pointwise hU hV hD hP hQ hP₀ hY negative B hscale hgapI hgapJ)
  exact ⟨hh.1, hh.2.trans_eq (fixedSourceCost_integrated_coefficient _ _ _ _ _ _ _ _ _ _)⟩

set_option maxHeartbeats 600000 in
theorem typeISecondCOpposite_fixed_mellin_bound {U V Cgeo D C P Q P₀ Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (negativeFrequencyWindow P) (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (fun _ hn => ne_of_gt (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) _ hn))) :
    Integrable (typeISecondCOppositeIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCOppositeIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 P₀ P)
          (columnEnergy Q B) (fixedLevelGain U Cgeo) := by
  have hh := integrable_and_norm_integral_le_exp
    (blockCoefficient_nonneg hU hV hP hQ (typeISecondCSource_window_one hY) hD
      (fixedSourceCost_nonneg _ _ _) (columnEnergy_nonneg Q B) (fixedLevelGain_nonneg _ _))
    (typeISecondCOppositeIntegrand_continuous hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B)
    (typeISecondCOpposite_fixed_pointwise hU hV hD hP hQ hP₀ hY negative B hscale hgapI hgapJ)
  exact ⟨hh.1, hh.2.trans_eq (fixedSourceCost_integrated_coefficient _ _ _ _ _ _ _ _ _ _)⟩

end
end Erdos287.PairPrimeMoment
