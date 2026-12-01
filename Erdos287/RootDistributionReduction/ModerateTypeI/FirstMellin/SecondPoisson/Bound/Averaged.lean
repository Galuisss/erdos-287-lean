import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Bound.Coefficient
import Erdos287.DIMellin.AveragedIntegral
import Erdos287.DIMellin.FullInverse

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe DIBilinear DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeISecondDI_divisor_le_M26 {N U V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hlevel : 4 * (U * V) ≤ N ^ (3 : ℕ))
    (l : ℕ+) (hl : (l : ℝ) ≤ 4 * (U * V)) :
    ((l : ℕ).divisors.card : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  simpa only [pow_one] using divisor_pow_le_tiny_rpow_M26 hN l.pos (hl.trans hlevel)
    (show 1 ≤ sieveDimension from sieveDimension_pos)

theorem typeISecondDI_blockCoefficient_mono {U V P Q Y D K E E' G : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hY : 1 ≤ Y) (hD : 0 ≤ D) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hE : E ≤ E') :
    blockCoefficient U V P Q Y D K E G ≤ blockCoefficient U V P Q Y D K E' G := by
  have hUV : 1 ≤ U * V := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hLY : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hLUV : 0 ≤ 1 + Real.log (2 * (U * V)) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * (U * V) by linarith)]
  let Z := (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) * K * D * U *
    Real.sqrt (V * P) * Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * G
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  calc
    _ = Z * Real.sqrt E := by unfold blockCoefficient Z; ring
    _ ≤ Z * Real.sqrt E' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hZ
    _ = _ := by unfold blockCoefficient Z; ring

set_option maxHeartbeats 600000 in
theorem typeISecondDI_sameSign_averaged_bound_M26 {N U V Cgeo D P Q P₀ Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 1 ≤ P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (τ : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hlevel : 4 * (U * V) ≤ N ^ (3 : ℕ))
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u : ℕ) (negative : Bool)
    (hgapI : ∀ (L : ℕ+) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s (natCarrier (frequencyWindow P))
        (natCarrier_nonzero _ (fun _ hn ↦ frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (natCarrier_nonzero _ (fun _ hn ↦ frequencyWindow_pos hn))) :
    ‖sameSignInverseGeometry D τ P P₀ Q Y hY
      (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negative)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain τ P₀ P)
        (typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A)
        (Real.sqrt (N ^ (1 / (10 : ℝ) ^ 18)) * averagedLevelGain (U * V) V Cgeo) := by
  let B := typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negative
  have hF : 1 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by positivity)
  have hb := sameSign_averaged_mellin_bound hU hV hD hP hQ hP₀ τ hY B hPL hscale
    hgapI hgapJ hF (fun l _ hl ↦ typeISecondDI_divisor_le_M26 hN hlevel l hl)
  rw [(sameSign_integral_eq_inverse hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B).2] at hb
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply typeISecondDI_blockCoefficient_mono hU hV (source_window_one hY) hD
    (by unfold naturalSourceGain; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _))
  exact typeISecondDICoefficient_energy_le f d R₀ H₀ ξ R H F α β A u negative Q

set_option maxHeartbeats 600000 in
theorem typeISecondDI_opposite_averaged_bound_M26 {N U V Cgeo D P Q P₀ Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 1 ≤ P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (τ : ℝ) (hY : 100 * Real.exp 3 ≤ Y)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hlevel : 4 * (U * V) ≤ N ^ (3 : ℕ))
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u : ℕ) (negative : Bool)
    (hgapI : ∀ (L : ℕ+) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s (negativeFrequencyWindow P)
        (fun _ hn ↦ ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (fun _ hn ↦ ne_of_gt (natCarrier_positive _ (fun _ hm ↦ frequencyWindow_pos hm) _ hn))) :
    ‖oppositeInverseGeometry D τ P P₀ Q Y hY
      (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negative)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain τ P₀ P)
        (typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A)
        (Real.sqrt (N ^ (1 / (10 : ℝ) ^ 18)) * averagedLevelGain (U * V) V Cgeo) := by
  let B := typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negative
  have hF : 1 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by positivity)
  have hb := opposite_averaged_mellin_bound hU hV hD hP hQ hP₀ τ hY B hPL hscale
    hgapI hgapJ hF (fun l _ hl ↦ typeISecondDI_divisor_le_M26 hN hlevel l hl)
  rw [(opposite_integral_eq_inverse hU (zero_lt_one.trans_le hV) D τ P P₀ Q Y hY B).2] at hb
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply typeISecondDI_blockCoefficient_mono hU hV (source_window_one hY) hD
    (by unfold naturalSourceGain; positivity)
    (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _))
  exact typeISecondDICoefficient_energy_le f d R₀ H₀ ξ R H F α β A u negative Q

end

end Erdos287.PairPrimeMoment
