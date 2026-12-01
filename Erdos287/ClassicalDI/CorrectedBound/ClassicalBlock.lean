import Erdos287.ClassicalDI.CorrectedBound.ClassicalSource
import Erdos287.ClassicalDI.CorrectedBound.FrequencySquare

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIMellin
open scoped SchwartzMap FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def classicalBlockFactor (x U V Q F Ycap : ℝ) (J : ℕ) : ℝ :=
  3 * (320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 +
    4 * (J + 1 : ℕ) ^ 2 * Threshold.spectralConstant * F *
      (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Ycap)) ^ 2 + x ^ (-180 : ℝ))

theorem physical_classical_KSq_M0 {x U V D C Q F Ycap : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hU : 1 < U) (hV : 1 ≤ V) (hQ : 1 ≤ Q) (hQL : Q ≤ U * V)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hQX : Q ≤ x ^ (3 : ℕ))
    (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F) (hYcap : 1 ≤ Ycap)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (hPL : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      secondHWindowScale j ≤ U * V)
    (hYlo : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q)
    (hYhi : ∀ j ∈ range (secondHRoundIndex (completionHeight spectralLoss x V C D) + 1),
      sourceWindowY U V C (secondHWindowScale j) Q ≤ Ycap) :
    ‖sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
        (typeISecondWindowPNats V) (sharedShortSignedWindow negativeW Q)
        (typeISecondCompactPNats C) (fun u v w => B u v w)‖ ^ 2 ≤
      classicalBlockFactor x U V Q F Ycap
        (secondHRoundIndex (completionHeight spectralLoss x V C D)) *
          correctedKSq U V Q C D *
          DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
            (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  let J := secondHRoundIndex (completionHeight spectralLoss x V C D)
  let E := DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
    (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w)
  let A := Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
    (1 + Real.log (2 * Ycap)) ^ 2 * nonzeroKSq U V C D * E
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hD0 := zero_lt_one.trans_le hD
  have hC0 := zero_lt_one.trans_le hC
  have hE : 0 ≤ E := DITail.coefficientMass_nonneg _ _ _ _
  have hNZ : 0 ≤ nonzeroKSq U V C D := by unfold nonzeroKSq; positivity
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      Threshold.spectralConstant_pos.le (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _))
        (sq_nonneg _)) hNZ) hE
  have hper (j : ℕ) (hj : j ∈ range (J + 1)) :
      (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) (secondHWindowScale j) *
        sourceGeometryBudget U V (secondHWindowScale j) Q (C / (2 * Real.pi)) D
          (sourceWindowY U V C (secondHWindowScale j) Q) F E (by
            have hp := secondHWindowScale_one_le j; positivity)) ^ 2 ≤ A := by
    have hY1 := typeISecondCSource_window_one (hYlo j hj)
    apply (finiteSourceBudget_classical_square hU hV hD0 hC0
      (secondHWindowScale_one_le j) (zero_lt_one.trans_le hQ) hY1
      (hPL j hj) hQL hF hE).trans
    have hlog := Real.log_le_log (show 0 < 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)
      (mul_le_mul_of_nonneg_left (hYhi j hj) (by norm_num : (0 : ℝ) ≤ 2))
    have hsq := pow_le_pow_left₀
      (show 0 ≤ 1 + Real.log (2 * sourceWindowY U V C (secondHWindowScale j) Q) by
        linarith [Real.log_nonneg (show 1 ≤ 2 * sourceWindowY U V C (secondHWindowScale j) Q by linarith)])
      (add_le_add (le_refl (1 : ℝ)) hlog) 2
    have hh := mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        nonzeroKSq U V C D * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Threshold.spectralConstant_pos.le
          (by linarith)) (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) hNZ) hE)
    dsimp only [A]
    convert hh using 1 <;> ring
  have hs : signedSpectralBudget U V D C Q F E hU0 hV0 J ^ 2 ≤ 4 * (J + 1 : ℕ) ^ 2 * A := by
    apply (signedSpectralBudget_square U V D C Q F E hU0 hV0 J).trans
    have hh := sum_le_sum hper
    simp only [sum_const, card_range, nsmul_eq_mul] at hh
    have hh' := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4 * (J + 1 : ℕ) by positivity)
    convert hh' using 1 <;> ring
  have hcor := nonzeroKSq_add_correction_le hU0.le hV0.le (zero_le_one.trans hQ) hC0.le hD0.le
  have hNZle : nonzeroKSq U V C D ≤ correctedKSq U V Q C D :=
    (le_add_of_nonneg_right (by positivity)).trans hcor
  have hZle : D ^ 2 * Q * U ≤ correctedKSq U V Q C D :=
    (le_add_of_nonneg_left hNZ).trans hcor
  have hK1 : 1 ≤ correctedKSq U V Q C D :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hD) hQ) hU.le).trans hZle
  have hlogQ := Real.log_nonneg (show 1 ≤ 2 * Q by linarith)
  have hlogV := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
  have hz := mul_le_mul_of_nonneg_left hZle
    (show 0 ≤ 320000 * (1 + Real.log (2 * Q)) ^ 3 * (1 + Real.log (4 * V)) ^ 3 * E by positivity)
  have hspec := mul_le_mul_of_nonneg_left hNZle
    (show 0 ≤ 4 * (J + 1 : ℕ) ^ 2 * Threshold.spectralConstant * F *
      (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Ycap)) ^ 2 * E by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        Threshold.spectralConstant_pos.le) (by linarith))
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hE)
  have htail := mul_le_mul_of_nonneg_left hK1
    (show 0 ≤ x ^ (-180 : ℝ) * E by
      exact mul_nonneg (Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _) hE)
  have hb := physical_block_square_M0 hx hU hV hQ hD hDX hC hCX hUX hVX hQX
    negativeW B (by linarith) hdiv hYlo
  apply hb.trans
  have hh := add_le_add (add_le_add hz (hs.trans (by
    dsimp only [A]
    convert hspec using 1 <;> ring))) htail
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)
  dsimp only [classicalBlockFactor]
  dsimp only [E] at hh'
  convert hh' using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
