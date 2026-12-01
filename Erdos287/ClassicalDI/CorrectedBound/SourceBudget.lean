import Erdos287.ClassicalDI.CorrectedBound.GeometryBound
import Erdos287.ClassicalDI.CorrectedBound.SourceEnergy

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
  PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def holomorphicSourceBudget (U V P Q D E : ℝ) : ℝ :=
  1600 * D * U * Real.sqrt (V * P) *
    Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * Real.sqrt E

def sourceGeometryBudget (U V P Q Cgeo D Y F E : ℝ)
    (hZ : 0 < (U * V) ^ 2 / P) : ℝ :=
  holomorphicSourceBudget U V P Q D E +
    spectralFamilyBudget U V Q Cgeo D Y 1
      (firstMassBudget U V P ((U * V) ^ 2 / P) F hZ) E

theorem spectralFamilyBudget_abel {U V Q Cgeo D Y d A R E : ℝ}
    (hU : 0 ≤ U) (hY : 1 ≤ Y) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (ξ : ℂ) (hA : A ≤ MellinBudget.abelCost ξ * R) :
    spectralFamilyBudget U V Q Cgeo D Y d A E ≤
      (MellinBudget.abelCost ξ * d) * spectralFamilyBudget U V Q Cgeo D Y 1 R E := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hroot : Real.sqrt (2 * D ^ 2 * U * A) ≤
      MellinBudget.abelCost ξ * Real.sqrt (2 * D ^ 2 * U * R) := by
    calc
      _ ≤ Real.sqrt (2 * D ^ 2 * U * (MellinBudget.abelCost ξ * R)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = Real.sqrt (MellinBudget.abelCost ξ * (2 * D ^ 2 * U * R)) := by congr 1; ring
      _ ≤ _ := sqrt_abel_mul_le ξ (by positivity)
  have hK : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
      classicalGain (U * V) V Cgeo :=
    mul_nonneg (by positivity) (classicalGain_nonneg _ _ _)
  unfold spectralFamilyBudget
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot hK) (Real.sqrt_nonneg _)).trans_eq
  ring

theorem sourceGeometryBudget_nonneg {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    0 ≤ sourceGeometryBudget U V P Q Cgeo D Y F E hZ := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  exact add_nonneg (by positivity)
    (mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem sameSign_source_pointwise {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hc : (∑ n ∈ frequencyWindow P, ‖typeISecondCHColumn P ξ n‖ ^ 2) ≤ 2 * P := by
    simpa only [typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
      using frequencyWindow_card hP.le
  have hb := sameSign_coprime_geometry_bound hU hV hP hQ hD hd
    (frequencyWindow P) (frequencyWindow Q) (typeISecondCHColumn P ξ)
    (typeISecondCBColumn C P Q Y B ξ) (fun _ hn => frequencyWindow_pos hn)
    (fun _ hn => frequencyWindow_pos hn)
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hscale (fun _ hn => (frequencyWindow_bounds hP.le hn).2)
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2) hc
  simp only [typeISecondCBColumn_norm] at hb
  have he := source_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
    (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
  have hholo :
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (columnEnergy Q B) ≤
      (MellinBudget.abelCost ξ * d) * holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
    have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ)
      (show 0 ≤ d * holomorphicSourceBudget U V P Q D (columnEnergy Q B) by
        unfold holomorphicSourceBudget; positivity)
    convert hh using 1 <;> unfold holomorphicSourceBudget <;> ring
  have hgeom : ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * d) *
        sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) hZ := by
    apply hb.trans
    change _ ≤ _
    convert add_le_add hholo hs using 1 <;>
      dsimp only [sourceGeometryBudget, columnEnergy] <;> ring
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.sourceTest_abel_fixed_budget hP hP₀ hY negative ξ)
    (sourceGeometryBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD hY1 hF
      (columnEnergy_nonneg Q B) hZ))

theorem opposite_source_pointwise {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        (2 * sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity)) := by
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hb := opposite_coprime_raw_geometry_bound hU hV hP hQ hD hd
    (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q))
    (typeISecondCHColumnInt P ξ)
    (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
    (fun _ hn => negativeFrequencyWindow_neg hn)
    (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hscale (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
  simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hb
  have he := source_negative_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
    (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
  have hholo : 0 ≤ holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
    unfold holomorphicSourceBudget
    positivity
  have hgeom : ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * d) *
        (2 * sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) hZ) := by
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans
    dsimp only [sourceGeometryBudget]
    have hh := mul_nonneg (mul_nonneg (MellinBudget.abelCost_nonneg ξ) hd) hholo
    dsimp only [columnEnergy] at *
    nlinarith
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.sourceTest_abel_fixed_budget hP hP₀ hY negative ξ)
    (mul_nonneg (by norm_num) (sourceGeometryBudget_nonneg
      (zero_lt_one.trans hU) hV hP hQ hD hY1 hF (columnEnergy_nonneg Q B) hZ)))

end

end Erdos287.ClassicalDI.CorrectedBound
