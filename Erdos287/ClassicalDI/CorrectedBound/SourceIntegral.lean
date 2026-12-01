import Erdos287.ClassicalDI.CorrectedBound.SourceBudget
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.Integral
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.OppositeRaw

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem sameSign_source_integral_bound {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  have hp := sameSign_source_pointwise (C := C) hU hV hD hP hQ hP₀ hY negative B hscale hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity))
    (typeISecondCSameSignIntegrand_continuous hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1 <;> ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

theorem opposite_source_integral_bound {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        2 * Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  have hp := opposite_source_pointwise (C := C) hU hV hD hP hQ hP₀ hY negative B hscale hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      (2 * sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity)))
    (typeISecondCOppositeIntegrand_continuous hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1 <;> ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

theorem sameSign_fullSource_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCSameSignFullSource D C P Q negative B‖ ≤
      Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  rw [typeISecondCSameSignFullSource_eq_integral hU hV hD hC hP hQ hY hscale]
  apply (sameSign_source_integral_bound hU hV hD.le hP hQ (by positivity) hY
    negative B ?_ hF hdiv).2
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem opposite_fullSource_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCOppositeFullSource D C P Q negative B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  rw [typeISecondCOppositeFullSource_eq_raw hU hV hC hP hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral hU hV hD hC hP hQ hY hscale]
  apply (opposite_source_integral_bound hU hV hD.le hP hQ (by positivity) hY
    negative B ?_ hF hdiv).2
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end

end Erdos287.ClassicalDI.CorrectedBound
