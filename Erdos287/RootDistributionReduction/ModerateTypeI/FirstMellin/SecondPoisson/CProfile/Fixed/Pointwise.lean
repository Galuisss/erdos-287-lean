import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Geometry
import Erdos287.DIBilinear.CoprimeExplicit

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSign_fixed_pointwise {U V Cgeo D C P Q P₀ Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow P)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q)) (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)))
    (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
      Real.exp 3100000 * blockCoefficient U V P Q Y D (fixedSourceCost 0 P₀ P)
        (columnEnergy Q B) (fixedLevelGain U Cgeo) * planeCauchyKernel ξ := by
  have hd : 0 ≤ fixedSourceCost 0 P₀ P * planeCauchyKernel ξ :=
    mul_nonneg (fixedSourceCost_nonneg _ _ _) (by unfold planeCauchyKernel; positivity)
  have hb := sameSign_coprime_fixed_raw_bound hU hV hD hP hQ hd
    (typeISecondCSource_window_one hY) (frequencyWindow P) (frequencyWindow Q)
    (fun _ => typeISecondCHColumn P ξ) (typeISecondCBColumn C P Q Y B ξ)
    (fun _ hn => frequencyWindow_pos hn) (fun _ hn => frequencyWindow_pos hn)
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (fun _ => typeISecondCSourceTest_fixed_budget hP hP₀ hY negative ξ)
    hscale (fun _ hn => (frequencyWindow_bounds hP.le hn).2)
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
    (fun _ => by
      simp only [typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
      exact frequencyWindow_card hP.le) hgapI hgapJ
  simp only [typeISecondCBColumn_norm] at hb
  convert hb using 1
  · rfl
  · unfold blockCoefficient columnEnergy
    ring

set_option maxHeartbeats 600000 in
theorem typeISecondCOpposite_fixed_pointwise {U V Cgeo D C P Q P₀ Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (negativeFrequencyWindow P) (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (fun _ hn => ne_of_gt (natCarrier_positive _ (fun _ hm => frequencyWindow_pos hm) _ hn)))
    (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
      Real.exp 3100000 * blockCoefficient U V P Q Y D (fixedSourceCost 0 P₀ P)
        (columnEnergy Q B) (fixedLevelGain U Cgeo) * planeCauchyKernel ξ := by
  have hd : 0 ≤ fixedSourceCost 0 P₀ P * planeCauchyKernel ξ :=
    mul_nonneg (fixedSourceCost_nonneg _ _ _) (by unfold planeCauchyKernel; positivity)
  have hb := opposite_coprime_fixed_raw_bound hU hV hD hP hQ hd
    (typeISecondCSource_window_one hY) (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q))
    (fun _ => typeISecondCHColumnInt P ξ)
    (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
    (fun _ hn => negativeFrequencyWindow_neg hn) (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (fun _ => typeISecondCSourceTest_fixed_budget hP hP₀ hY negative ξ)
    hscale (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
    (fun _ => by
      simp only [SpectralProbe.ExchangeBudget.coefficientMass, typeISecondCHColumnInt_norm,
        one_pow, sum_const, nsmul_eq_mul, mul_one]
      exact negativeFrequencyWindow_card hP.le) hgapI hgapJ
  simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hb
  convert hb using 1
  · rfl
  · unfold blockCoefficient columnEnergy
    ring

end
end Erdos287.PairPrimeMoment
