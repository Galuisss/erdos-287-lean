import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Geometry
import Erdos287.DIMellin.Integration

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

theorem typeISecondCSourceTest_continuous_physical (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) (x : ℝ) :
    Continuous (fun ξ : ℂ ↦ (typeISecondCSourceTest a Y hY ξ.re ξ.im).physical x) := by
  by_cases hx : 0 < x
  · simp_rw [typeISecondCSourceTest_physical a hY _ _ hx]
    unfold geometricMellinPhase typeIFirstMellinDensity typeISecondLogPhiDensity
    fun_prop
  · simp only [LogTest.physical, ite_eq_right hx]
    fun_prop

theorem typeISecondCSourceGeometry_continuous {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (a : ℝ) {Y : ℝ} (hY : 100 * Real.exp 6 ≤ Y) :
    Continuous (fun ξ : ℂ ↦ DoubleHeight.mixedPhysicalGeometricSum hu hv hn hm
      (div_pos (Real.exp_pos (-10)) (zero_lt_one.trans_le (typeISecondCSource_window_one hY)))
        (typeISecondCSourceTest a Y hY ξ.re ξ.im).physical) := by
  unfold DoubleHeight.mixedPhysicalGeometricSum
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  exact (continuous_const : Continuous (fun _ : ℂ ↦ (1 / mixedRealModulus q : ℝ))).smul
    (typeISecondCSourceTest_continuous_physical a hY (DoubleHeight.mixedPhysicalArgument n m q))

theorem typeISecondCSameSignIntegrand_continuous {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B) := by
  unfold typeISecondCSameSignIntegrand sameSignSubfamilyGeometry sameSignSubfamilyPhysicalTerm sameSignMixedGeometry
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m hm
  apply continuous_finsetSum
  intro n hn
  apply Continuous.mul
  · unfold typeISecondCHColumn typeISecondCBColumn geometricMellinPhase
    fun_prop
  · exact typeISecondCSourceGeometry_continuous _ _ _ _ _ hY

theorem typeISecondCOppositeIntegrand_continuous {U V : ℝ} (hU : 1 < U) (hV : 0 < V)
    (D C P P₀ Q Y : ℝ) (hY : 100 * Real.exp 6 ≤ Y) (negative : Bool)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) :
    Continuous (typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B) := by
  unfold typeISecondCOppositeIntegrand subfamilyOppositeRawGeometry mixedOppositeRawGeometry
  apply continuous_finsetSum
  intro q hq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro m hm
  apply continuous_finsetSum
  intro n hn
  apply Continuous.mul
  · unfold typeISecondCHColumnInt typeISecondCBColumn natCoefficient geometricMellinPhase
    fun_prop
  · exact typeISecondCSourceGeometry_continuous _ _ _ _ _ hY

set_option maxHeartbeats 600000 in
theorem typeISecondCSameSign_mellin_bound {U V Cgeo D C P Q P₀ Y : ℝ}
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
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCSameSignIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCSameSignIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 P₀ P)
          (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) := by
  have hh := integrable_and_norm_integral_le_exp
    (blockCoefficient_nonneg hU hV (zero_lt_one.trans_le hP) hQ (typeISecondCSource_window_one hY) hD
      (fixedSourceCost_nonneg _ _ _) (columnEnergy_nonneg Q B)
      (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _)))
    (typeISecondCSameSignIntegrand_continuous hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B)
    (typeISecondCSameSign_pointwise hU hV hD hP hQ hP₀ hY negative B hPL hscale hgapI hgapJ hF hdiv)
  exact ⟨hh.1, hh.2.trans_eq (fixedSourceCost_integrated_coefficient _ _ _ _ _ _ _ _ _ _)⟩

set_option maxHeartbeats 600000 in
theorem typeISecondCOpposite_mellin_bound {U V Cgeo D C P Q P₀ Y : ℝ}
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
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) → ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCOppositeIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCOppositeIntegrand hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.exp 4200000 * blockCoefficient U V P Q Y D (naturalSourceGain 0 P₀ P)
          (columnEnergy Q B) (Real.sqrt F * averagedLevelGain (U * V) V Cgeo) := by
  have hh := integrable_and_norm_integral_le_exp
    (blockCoefficient_nonneg hU hV (zero_lt_one.trans_le hP) hQ (typeISecondCSource_window_one hY) hD
      (fixedSourceCost_nonneg _ _ _) (columnEnergy_nonneg Q B)
      (mul_nonneg (Real.sqrt_nonneg _) (averagedLevelGain_nonneg _ _ _)))
    (typeISecondCOppositeIntegrand_continuous hU (zero_lt_one.trans_le hV) D C P P₀ Q Y hY negative B)
    (typeISecondCOpposite_pointwise hU hV hD hP hQ hP₀ hY negative B hPL hscale hgapI hgapJ hF hdiv)
  exact ⟨hh.1, hh.2.trans_eq (fixedSourceCost_integrated_coefficient _ _ _ _ _ _ _ _ _ _)⟩

end

end Erdos287.PairPrimeMoment
