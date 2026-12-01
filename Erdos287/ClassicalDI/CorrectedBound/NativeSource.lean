import Erdos287.ClassicalDI.CorrectedBound.SourceIntegral
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.FixedDictionary.Finite
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.JoinedSource

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem sourceGeometryBudget_mono_energy {U V P Q Cgeo D Y F E E' : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hZ : 0 < (U * V) ^ 2 / P) (hE : E ≤ E') :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ ≤
      sourceGeometryBudget U V P Q Cgeo D Y F E' hZ := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity)))
      (mul_nonneg (mul_nonneg (by positivity) (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _))

theorem fullSwitch_source_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative opposite : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCFullSwitch D C P Q negative opposite B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  unfold typeISecondCFullSwitch
  split_ifs
  · exact opposite_fullSource_bound hU hV hD hC hP hQ hY hscale negative B hF hdiv
  · have hh := sameSign_fullSource_bound hU hV hD hC hP hQ hY hscale negative B hF hdiv
    have hp : 0 ≤ Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (fixedSourceCost_nonneg _ _ _))
        (sourceGeometryBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD.le
          (typeISecondCSource_window_one hY) hF (columnEnergy_nonneg Q B) (by positivity))
    linarith

theorem typeI_native_signed_source_bound {U V D C P Q Y Fdiv : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hF : 0 ≤ Fdiv)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ Fdiv)
    (u : ℕ+) (hu : U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U)
    (negativeH negativeW : Bool) (f : ArithmeticFunction ℂ) (d : ℕ)
    (R₀ H₀ ξ : ℝ) (R H : Finset ℕ) (F : ℕ) [NeZero F] (α β : ZMod F) (A : ℤ) :
    ‖typeISecondFixedSignedBlock D C P Q V u negativeH negativeW
      (typeIFirstNativeB f d R₀ H₀ ξ R H F α β A)‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y Fdiv
          (typeIFirstCoefficientEnergy f d R₀ H₀ ξ
            (typeIFirstOffDiagonal (typeIFirstRowCarrier R H F α β ×ˢ
              typeIFirstRowCarrier R H F α β) A) A) (by positivity) := by
  rw [typeISecond_fixed_signed_dictionary D C P Q u (typeISecond_window_mem u hu)]
  have hh := fullSwitch_source_bound hU hV hD hC hP hQ hY hscale negativeH
    (Bool.xor negativeH negativeW)
    (typeISecondDICoefficient (U := U) (V := V) f d R₀ H₀ ξ R H F α β A u negativeW)
    hF hdiv
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _))
  exact sourceGeometryBudget_mono_energy (zero_lt_one.trans hU) hV hP hQ hD.le
    (typeISecondCSource_window_one hY) (by positivity)
    (typeISecondDICoefficient_energy_le f d R₀ H₀ ξ R H F α β A u negativeW Q)

theorem typeII_native_signed_source_bound {U V D C P Q Y Fdiv : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hF : 0 ≤ Fdiv)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ Fdiv)
    (negativeH negativeW : Bool) (Δ : ℕ) (A K : Finset ℕ) (Kt ℓ : ℕ) (G : ℝ)
    (N H : Finset ℕ) (J : ℕ → ℕ → ℕ) (β : ℕ → ℕ → ℕ → ℕ → ℂ)
    (τ z y : ℝ) (a : ℤ) (Js : Finset ℕ) (W : Finset ℤ) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW
      (sharedShortDIPhysicalB Δ A K Kt ℓ G N H J β τ z y a Js W)‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y Fdiv
          (∑ v ∈ A, ∑ j ∈ Js, ∑ w ∈ W,
            ‖sharedShortDIJoinedColumn A K Kt ℓ G N H J β τ z y a v j w‖ ^ 2)
          (by positivity) := by
  rw [sharedShortDIPhysical_signed_dictionary]
  have hh := fullSwitch_source_bound hU hV hD hC hP hQ hY hscale negativeH
    (Bool.xor negativeH negativeW)
    (sharedShortDIPhysicalCoefficient (U := U) (V := V) Δ negativeW
      A K Kt ℓ G N H J β τ z y a Js W) hF hdiv
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (fixedSourceCost_nonneg _ _ _))
  exact sourceGeometryBudget_mono_energy (zero_lt_one.trans hU) hV hP hQ hD.le
    (typeISecondCSource_window_one hY) (by positivity)
    (sharedShortDIPhysicalCoefficient_energy_le Q Δ negativeW A K Kt ℓ G N H J β τ z y a Js W)

end

end Erdos287.ClassicalDI.CorrectedBound
