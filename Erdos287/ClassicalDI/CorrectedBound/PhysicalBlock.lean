import Erdos287.ClassicalDI.CorrectedBound.PhysicalSource
import Erdos287.ClassicalDI.CorrectedBound.CutoffTrim
import Erdos287.ClassicalDI.CorrectedBound.Zero

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def sourceWindowY (U V C P Q : ℝ) : ℝ :=
  V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q))

def signedSpectralBudget (U V D C Q F E : ℝ) (hU : 0 < U) (hV : 0 < V) (J : ℕ) : ℝ :=
  ∑ _negativeH : Bool, ∑ j ∈ range (J + 1),
    2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
      sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
        (sourceWindowY U V C (secondHWindowScale j) Q) F E
        (by have hp := secondHWindowScale_one_le j; positivity)

def signedZeroBudget (D U V Q E : ℝ) : ℝ :=
  Real.sqrt (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
    (1 + Real.log (4 * V)) ^ 3 * E)

theorem physical_block_bound_M0 {x U V D C Q F : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hY : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q) :
    let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
      (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ≤
      signedZeroBudget D U V Q E +
        signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) +
        x ^ (-90 : ℝ) * Real.sqrt E := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  have hUw (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) :
      U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds (zero_lt_one.trans hU).le (mem_subtype.mp hu)
  have hVw (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) :
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds (zero_lt_one.trans_le hV).le (mem_subtype.mp hv)
  have ht := rounded_compact_tail_M0 hx hD hDX hC hCX hUX hVX hQX
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
    (fun u hu => (hUw u hu).2) (fun v hv => (hVw v hv).2)
    (sharedShortSignedWindow_card negativeW (zero_le_one.trans hQ)) (fun u v w => B u v w)
  rw [← sharedShortPhysicalBlock_eq_blockCount] at ht
  have hz := signed_zero_norm_sq_le DICutoff.order (zero_le_one.trans hD)
    (zero_lt_one.trans_le hC) hU.le hV (show 1 ≤ 2 * Q by linarith)
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negativeW Q) (fun u hu => (hUw u hu).2)
    (fun v hv => ⟨(hVw v hv).1, (hVw v hv).2.trans (by linarith)⟩)
    (sharedShortSignedWindow_ne_zero negativeW Q)
    (fun w hw => (sharedShortSignedWindow_bounds negativeW (zero_le_one.trans hQ) w hw).2)
    (fun u v w => B u v w)
  have hz' := Real.le_sqrt_of_sq_le hz
  have hs : ‖∑ negativeH : Bool, ∑ j ∈ range (J + 1),
      sharedShortJointSignedBlock D C (secondHWindowScale j) Q U V negativeH negativeW B‖ ≤
      signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU)
        (zero_lt_one.trans_le hV) J := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
    apply sum_le_sum
    intro negativeH _
    apply sum_le_sum
    intro j hj
    exact physical_signed_source_bound hU (zero_lt_one.trans_le hV)
      (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hC)
      (zero_lt_one.trans_le (secondHWindowScale_one_le j)) (zero_lt_one.trans_le hQ)
      (hY j hj) rfl negativeH negativeW B hF hdiv
  rw [sharedShortPhysicalBlock_signed_rounded_decomposition D C Q U V negativeW J]
  exact norm_add₃_le.trans (add_le_add (add_le_add hz' hs) ht)

end

end Erdos287.ClassicalDI.CorrectedBound
