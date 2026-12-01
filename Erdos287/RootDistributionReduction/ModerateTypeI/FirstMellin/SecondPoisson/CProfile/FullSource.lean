import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Complete
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.NativeBound

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin DoubleHeight
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false

def typeISecondCSameSignFullSource {U V : ℝ} (D C P Q : ℝ) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ∑ m : frequencyWindow P, ∑ n : frequencyWindow Q,
    ∑ c ∈ typeISecondCCompactModuli q.val.val.1 q.val.val.2 C,
      (B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
        mixedKloostermanSum c (n : ℤ) (m : ℤ)) *
          typeISecondCPrimitiveKernel D C ((unitRegularSign negative : ℤ) : ℝ) m c

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignFullSource_eq_raw {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignFullSource D C P Q negative B =
      typeISecondCSameSignRawSource D C P Q Y hY negative B := by
  classical
  unfold typeISecondCSameSignFullSource typeISecondCSameSignRawSource
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have hqUV := dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV.le q.val
  have hh := typeISecondCPrimitive_complete (D := D) (ε := ((unitRegularSign negative : ℤ) : ℝ))
    (coprimePair_left_pos q) (coprimePair_right_pos q)
    (frequencyWindow_pos m.property) (frequencyWindow_pos n.property) (zero_lt_one.trans hU) hV hC hP hQ
    hY hqUV.1 hqUV.2 (frequencyWindow_bounds hP.le m.property) (frequencyWindow_bounds hQ.le n.property)
    hscale (fun c ↦ B q n * ((D / ((q.val.val.2 : ℝ) * c.val) : ℝ) : ℂ) *
      mixedKloostermanSum c (n : ℤ) (m : ℤ))
  apply hh.trans
  symm
  apply typeISecond_sum_subtype_eq
  intro c
  rfl

theorem typeISecondCSameSignFullSource_eq_integral {U V D C P Q Y : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    typeISecondCSameSignFullSource D C P Q negative B =
      ∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P (2 * V * C / D) Q Y hY negative B ξ := by
  rw [typeISecondCSameSignFullSource_eq_raw hU hV hC hP hQ hY hscale,
    typeISecondCSameSignRawSource_eq_integral hU hV hD hC hP hQ hY hscale]

attribute [local irreducible] sieveDimension M26 DICutoff.order

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSignFullSource_averaged_bound_M26 {N U V D C P Q Y : ℝ}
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
    ‖typeISecondCSameSignFullSource D C P Q negativeFourier
      (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeB)‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D
        (naturalSourceGain 0 (2 * V * C / D) P)
        (typeIFirstCoefficientEnergy f d R₀ H₀ ξ
          (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
            typeIFirstRowCarrier R H F α β) A) A)
        (Real.sqrt (N ^ (1 / (10 : ℝ) ^ 18)) * averagedLevelGain (U * V) V (C / (2 * Real.pi))) := by
  rw [typeISecondCSameSignFullSource_eq_raw hU (zero_lt_one.trans_le hV) hC (zero_lt_one.trans_le hP) hQ hY hscale]
  exact typeISecondCSameSignRawSource_averaged_bound_M26 hN hU hV hD hC hP hQ hY hscale hPL hlevel
    hgapI hgapJ f d R₀ H₀ ξ R H F α β A u negativeB negativeFourier

end

end Erdos287.PairPrimeMoment
