import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Fixed.Integral
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.OppositeRaw

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

theorem typeISecondCSameSignFullSource_fixed_bound {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hgapI : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow P)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) :
    ‖typeISecondCSameSignFullSource D C P Q negative B‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 (2 * V * C / D) P)
        (columnEnergy Q B) (fixedLevelGain U (C / (2 * Real.pi))) := by
  have hP₀ : 0 < 2 * V * C / D := by positivity
  have hscale' : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]
    field_simp
  rw [typeISecondCSameSignFullSource_eq_integral hU (zero_lt_one.trans_le hV) hD hC hP hQ hY hscale]
  exact (typeISecondCSameSign_fixed_mellin_bound hU hV hD.le hP hQ hP₀ hY negative B
    hscale' hgapI hgapJ).2

theorem typeISecondCOppositeFullSource_fixed_bound {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hgapI : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (negativeFrequencyWindow P) (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (fun _ hn => ne_of_gt (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) _ hn))) :
    ‖typeISecondCOppositeFullSource D C P Q negative B‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 (2 * V * C / D) P)
        (columnEnergy Q B) (fixedLevelGain U (C / (2 * Real.pi))) := by
  have hP₀ : 0 < 2 * V * C / D := by positivity
  have hscale' : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]
    field_simp
  rw [typeISecondCOppositeFullSource_eq_raw hU (zero_lt_one.trans_le hV) hC hP hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral hU (zero_lt_one.trans_le hV) hD hC hP hQ hY hscale]
  exact (typeISecondCOpposite_fixed_mellin_bound hU hV hD.le hP hQ hP₀ hY negative B
    hscale' hgapI hgapJ).2

end
end Erdos287.PairPrimeMoment
