import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Scales
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.SourceBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Bound.Averaged

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false

def typeISecondCHColumn (P : ℝ) (ξ : ℂ) (m : ℕ) : ℂ :=
  geometricMellinPhase ((ξ.re + ξ.im) / 2) ((m : ℝ) / P)

def typeISecondCHColumnInt (P : ℝ) (ξ : ℂ) (m : ℤ) : ℂ :=
  geometricMellinPhase ((ξ.re + ξ.im) / 2) ((m.natAbs : ℝ) / P)

def typeISecondCBColumn {U V : ℝ} (C P Q Y : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (ξ : ℂ) (q : coprimeDyadicPairs U V) (n : ℕ) : ℂ :=
  B q n * geometricMellinPhase (-ξ.re) ((q.val.val.2 : ℝ) / V) *
    geometricMellinPhase (ξ.im - ξ.re) (typeISecondCPhaseScale Y P Q C q.val.val.1 q.val.val.2) *
      geometricMellinPhase ((ξ.im - ξ.re) / 2) ((n : ℝ) / Q)

theorem typeISecondCHColumn_norm (P : ℝ) (ξ : ℂ) (m : ℕ) : ‖typeISecondCHColumn P ξ m‖ = 1 :=
  geometricMellinPhase_norm _ _

theorem typeISecondCHColumnInt_norm (P : ℝ) (ξ : ℂ) (m : ℤ) : ‖typeISecondCHColumnInt P ξ m‖ = 1 :=
  geometricMellinPhase_norm _ _

theorem typeISecondCBColumn_norm {U V : ℝ} (C P Q Y : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (ξ : ℂ) (q : coprimeDyadicPairs U V) (n : ℕ) :
    ‖typeISecondCBColumn C P Q Y B ξ q n‖ = ‖B q n‖ := by
  simp only [typeISecondCBColumn, norm_mul, geometricMellinPhase_norm, mul_one]

theorem typeISecondCSource_window_one {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) : 1 ≤ Y := by
  have hh : 1 ≤ Real.exp 6 := Real.one_le_exp_iff.mpr (by norm_num)
  linarith

def typeISecondCSameSignIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D
    (frequencyWindow P) (frequencyWindow Q) (typeISecondCHColumn P ξ) (typeISecondCBColumn C P Q Y B ξ)
    (fun _ hn ↦ frequencyWindow_pos hn) (fun _ hn ↦ frequencyWindow_pos hn)
    (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (zero_lt_one.trans_le (typeISecondCSource_window_one hY))

def typeISecondCOppositeIntegrand {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V)
      (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q)) (typeISecondCHColumnInt P ξ)
      (fun q ↦ natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
      (fun _ hn ↦ negativeFrequencyWindow_neg hn)
      (natCarrier_positive _ (fun _ hn ↦ frequencyWindow_pos hn))
      (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
      (zero_lt_one.trans_le (typeISecondCSource_window_one hY)) q

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSign_pointwise {U V Cgeo D C P Q P₀ Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 1 ≤ P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (L : ℕ+) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s (natCarrier (frequencyWindow P))
        (natCarrier_nonzero _ (fun _ hn ↦ frequencyWindow_pos hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q)) (natCarrier_nonzero _ (fun _ hn ↦ frequencyWindow_pos hn)))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F)
    (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
      Real.exp 3100000 * blockCoefficient U V P Q Y D (fixedSourceCost 0 P₀ P)
        (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) * planeCauchyKernel ξ := by
  have hd : 0 ≤ fixedSourceCost 0 P₀ P * planeCauchyKernel ξ :=
    mul_nonneg (fixedSourceCost_nonneg _ _ _) (by unfold planeCauchyKernel; positivity)
  have hb := sameSign_coprime_averaged_bound hU hV hP hQ hD hd hPL
    (frequencyWindow P) (frequencyWindow Q) (typeISecondCHColumn P ξ) (typeISecondCBColumn C P Q Y B ξ)
    (fun _ hn ↦ frequencyWindow_pos hn) (fun _ hn ↦ frequencyWindow_pos hn)
    (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (typeISecondCSource_window_one hY)
    (fun _ ↦ typeISecondCSourceTest_fixed_budget (zero_lt_one.trans_le hP) hP₀ hY negative ξ)
    hscale (fun _ hn ↦ (frequencyWindow_bounds (zero_le_one.trans hP) hn).1)
    (fun _ hn ↦ (frequencyWindow_bounds (zero_le_one.trans hP) hn).2)
    (fun _ hn ↦ (frequencyWindow_bounds hQ.le hn).2)
    (by simp only [typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact frequencyWindow_card (zero_le_one.trans hP))
    hgapI hgapJ hF hdiv
  simp only [typeISecondCBColumn_norm] at hb
  convert hb using 1
  · rfl
  · unfold blockCoefficient columnEnergy
    ring

set_option maxHeartbeats 600000 in
theorem typeISecondCOpposite_pointwise {U V Cgeo D C P Q P₀ Y : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 ≤ D) (hP : 1 ≤ P) (hQ : 0 < Q) (hP₀ : 0 < P₀)
    (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hgapI : ∀ (L : ℕ+) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap L.pos s (negativeFrequencyWindow P)
        (fun _ hn ↦ ne_of_lt (negativeFrequencyWindow_neg hn)))
    (hgapJ : ∀ (q : coprimeDyadicPairs U V) (s : ℝ), 1 / 4 ≤ s →
      SingleExchange.RadialGap (dyadicPairLevel_pos hU (zero_lt_one.trans_le hV) q.val) s
        (natCarrier (frequencyWindow Q))
        (fun _ hn ↦ ne_of_gt (natCarrier_positive _ (fun _ hm ↦ frequencyWindow_pos hm) _ hn)))
    {F : ℝ} (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F)
    (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
      Real.exp 3100000 * blockCoefficient U V P Q Y D (fixedSourceCost 0 P₀ P)
        (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) * planeCauchyKernel ξ := by
  have hd : 0 ≤ fixedSourceCost 0 P₀ P * planeCauchyKernel ξ :=
    mul_nonneg (fixedSourceCost_nonneg _ _ _) (by unfold planeCauchyKernel; positivity)
  have hb := opposite_coprime_averaged_raw_bound hU hV hP hQ hD hd hPL
    (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q)) (typeISecondCHColumnInt P ξ)
    (fun q ↦ natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
    (fun _ hn ↦ negativeFrequencyWindow_neg hn)
    (natCarrier_positive _ (fun _ hn ↦ frequencyWindow_pos hn))
    (fun _ ↦ typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    (typeISecondCSource_window_one hY)
    (fun _ ↦ typeISecondCSourceTest_fixed_budget (zero_lt_one.trans_le hP) hP₀ hY negative ξ)
    hscale (fun _ hn ↦ (negativeFrequencyWindow_bounds (zero_le_one.trans hP) hn).1)
    (fun _ hn ↦ (negativeFrequencyWindow_bounds (zero_le_one.trans hP) hn).2)
    (natCarrier_length _ (fun _ hn ↦ (frequencyWindow_bounds hQ.le hn).2))
    (by simp only [SpectralProbe.ExchangeBudget.coefficientMass, typeISecondCHColumnInt_norm,
      one_pow, sum_const, nsmul_eq_mul, mul_one]; exact negativeFrequencyWindow_card (zero_le_one.trans hP))
    hgapI hgapJ hF hdiv
  simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hb
  convert hb using 1
  · rfl
  · unfold blockCoefficient columnEnergy
    ring

end

end Erdos287.PairPrimeMoment
