import Erdos287.DIMellin.FixedSource

/-! The original averaged native estimate at every pair of source frequencies. -/

namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage
open SpectralProbe.ExchangeBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sameSign_averaged_pointwise {U V Cgeo D P Q P₀ Y F : ℝ}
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
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F)
    (ξ : ℂ) :
    ‖sameSignIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B ξ‖ ≤
      Real.exp 3100000 * blockCoefficient U V P Q Y D (fixedSourceCost τ P₀ P)
        (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) * planeCauchyKernel ξ := by
  have hP0 := zero_lt_one.trans_le hP
  have hd : 0 ≤ fixedSourceCost τ P₀ P * planeCauchyKernel ξ :=
    mul_nonneg (fixedSourceCost_nonneg _ _ _) (by unfold planeCauchyKernel; positivity)
  have hb := sameSign_coprime_averaged_bound hU hV hP hQ hD hd hPL
    (frequencyWindow P) (frequencyWindow Q) (hColumnNat P ξ) (bColumnNat Q B ξ)
    (fun _ hn => frequencyWindow_pos hn) (fun _ hn => frequencyWindow_pos hn)
    (fun _ => nativeSource false τ P P₀ Y hY ξ) (source_window_one hY)
    (fun _ => nativeSource_exp_budget false τ hP₀ hP0 hY ξ) hscale
    (fun _ hn => (frequencyWindow_bounds hP0.le hn).1) (fun _ hn => (frequencyWindow_bounds hP0.le hn).2)
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2)
    (by rw [hColumnNat_energy]; exact frequencyWindow_card hP0.le) hgapI hgapJ hF hdiv
  simp only [bColumnNat_norm] at hb
  convert hb using 1 <;> first | rfl | (dsimp only [blockCoefficient, columnEnergy]; ring)

theorem opposite_averaged_pointwise {U V Cgeo D P Q P₀ Y F : ℝ}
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
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F)
    (ξ : ℂ) :
    ‖oppositeIntegrand hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B ξ‖ ≤
      Real.exp 3100000 * blockCoefficient U V P Q Y D (fixedSourceCost τ P₀ P)
        (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) * planeCauchyKernel ξ := by
  have hP0 := zero_lt_one.trans_le hP
  have hd : 0 ≤ fixedSourceCost τ P₀ P * planeCauchyKernel ξ :=
    mul_nonneg (fixedSourceCost_nonneg _ _ _) (by unfold planeCauchyKernel; positivity)
  have hb := opposite_coprime_averaged_raw_bound hU hV hP hQ hD hd hPL
    (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q)) (hColumnInt P ξ)
    (fun q => natCoefficient (bColumnNat Q B ξ q))
    (fun _ hn => negativeFrequencyWindow_neg hn) (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
    (fun _ => nativeSource true τ P P₀ Y hY ξ) (source_window_one hY)
    (fun _ => nativeSource_exp_budget true τ hP₀ hP0 hY ξ) hscale
    (fun _ hn => (negativeFrequencyWindow_bounds hP0.le hn).1) (fun _ hn => (negativeFrequencyWindow_bounds hP0.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
    (by rw [coefficientMass, hColumnInt_energy]; exact negativeFrequencyWindow_card hP0.le) hgapI hgapJ hF hdiv
  simp only [natCoefficient_energy, bColumnNat_norm] at hb
  convert hb using 1 <;> first | rfl | (dsimp only [blockCoefficient, columnEnergy]; ring)

end
end Erdos287.DIMellin
