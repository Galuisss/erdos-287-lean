import Erdos287.ClassicalDI.CorrectedBound.PhysicalBlock
import Mathlib.Algebra.Order.Chebyshev

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIMellin
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem signedSpectralBudget_square (U V D C Q F E : ℝ)
    (hU : 0 < U) (hV : 0 < V) (J : ℕ) :
    signedSpectralBudget U V D C Q F E hU hV J ^ 2 ≤
      4 * (J + 1 : ℕ) * ∑ j ∈ range (J + 1),
        (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
          sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
            (sourceWindowY U V C (secondHWindowScale j) Q) F E
            (by have hp := secondHWindowScale_one_le j; positivity)) ^ 2 := by
  let f (j : ℕ) := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
    sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
      (sourceWindowY U V C (secondHWindowScale j) Q) F E
      (by have hp := secondHWindowScale_one_le j; positivity)
  have hh := sq_sum_le_card_mul_sum_sq (s := range (J + 1)) (f := f)
  have ht : signedSpectralBudget U V D C Q F E hU hV J = 2 * ∑ j ∈ range (J + 1), f j := by
    simp only [signedSpectralBudget, sum_const, card_univ, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat, f]
  rw [ht, mul_pow]
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)
  simp only [card_range, f] at hh'
  convert hh' using 1 <;> ring

theorem physical_block_square_M0 {x U V D C Q F : ℝ}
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
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      3 * (160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * E +
        signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
          (secondHRoundIndex (completionHeight spectralLoss x V C D)) ^ 2 +
        x ^ (-180 : ℝ) * E) := by
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  let S := signedSpectralBudget U V D C Q F E (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)
    (secondHRoundIndex (completionHeight spectralLoss x V C D))
  let Z := signedZeroBudget D U V Q E
  let T := x ^ (-90 : ℝ) * Real.sqrt E
  have hE : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _
  have hx0 := Threshold.pos_of_quarter_le hx
  have hb := physical_block_bound_M0 hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B hF hdiv hY
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hthree : (Z + S + T) ^ 2 ≤ 3 * (Z ^ 2 + S ^ 2 + T ^ 2) := by
    nlinarith [sq_nonneg (Z - S), sq_nonneg (Z - T), sq_nonneg (S - T)]
  have hz : Z ^ 2 = 160000 * D ^ 2 * U * (2 * Q) * (1 + Real.log (2 * Q)) ^ 3 *
      (1 + Real.log (4 * V)) ^ 3 * E := by
    have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
    have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    exact Real.sq_sqrt (by positivity)
  have ht : T ^ 2 = x ^ (-180 : ℝ) * E := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hE, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  exact hs.trans (hthree.trans_eq (by rw [hz, ht]))

end

end Erdos287.ClassicalDI.CorrectedBound
