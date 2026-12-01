import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Raw

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] sieveDimension M26 DICutoff.order

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignRawSource_averaged_bound_M26 {N U V D C P Q Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C) (hP : 1 ≤ P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ)) (hlevel : 4 * (U * V) ≤ N ^ (3 : ℕ))
    (hgapI : ∀ (L : ℕ+) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s (natCarrier (frequencyWindow P))
        (natCarrier_nonzero _ (fun _ hn ↦ frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q)) (natCarrier_nonzero _ (fun _ hn ↦ frequencyWindow_pos hn)))
    (f : ArithmeticFunction ℂ) (d : ℕ) (R₀ H₀ ξ : ℝ) (R H : Finset ℕ)
    (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) (u : ℕ) (negativeB negativeFourier : Bool) :
    ‖typeISecondCSameSignRawSource D C P Q Y hY negativeFourier
      (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeB)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D
        (naturalSourceGain 0 (2 * V * C / D) P)
        (typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A)
        (Real.sqrt (N ^ (1 / (10 : ℝ) ^ 18)) * averagedLevelGain (U * V) V (C / (2 * Real.pi))) := by
  let B := typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeB
  have hP₀ : 0 < 2 * V * C / D := by positivity
  have hscale' : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]
    field_simp <;> ring
  have hF : 1 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    Real.one_le_rpow (one_lt_of_M26_quarter_le hN).le (by positivity)
  have hb := typeISecondCSameSign_mellin_bound (C := C) hU hV hD.le hP hQ hP₀ hY negativeFourier B hPL hscale'
    hgapI hgapJ hF (fun l _ hl ↦ typeISecondDI_divisor_le_M26 hN hlevel l hl)
  rw [← typeISecondCSameSignRawSource_eq_integral hU (zero_lt_one.trans_le hV) hD hC
    (zero_lt_one.trans_le hP) hQ hY hscale negativeFourier B] at hb
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply typeISecondDI_blockCoefficient_mono hU hV (typeISecondCSource_window_one hY) hD.le
    (naturalSourceGain_nonneg _ _ _) (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _))
  exact typeISecondDICoefficient_energy_le f d R₀ H₀ ξ R H F α β A u negativeB Q

end

end Erdos287.PairPrimeMoment
