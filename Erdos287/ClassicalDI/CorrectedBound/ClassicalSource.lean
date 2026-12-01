import Erdos287.ClassicalDI.CorrectedBound.AverageInput
import Erdos287.ClassicalDI.CorrectedBound.Numerical
import Erdos287.ClassicalDI.CorrectedBound.BudgetSquare

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false

theorem finiteSourceBudget_classical_square {U V D C P Q Y F E : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 1 ≤ Y)
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V) (hF : 1 ≤ F) (hE : 0 ≤ E) :
    (2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
      sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)) ^ 2 ≤
      Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        (1 + Real.log (2 * Y)) ^ 2 * nonzeroKSq U V C D * E := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL : 1 ≤ U * V := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hCM : 1 ≤ averagedMassConstant := by
    have he : 1 ≤ Real.exp (301000 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    have hc := IntervalMean.averageConstant_pos
    unfold averagedMassConstant
    linarith
  have hpower : 1 ≤ (U * V) ^ (5 * IntervalMean.d) :=
    Real.one_le_rpow hL (by have hd := IntervalMean.d_pos; positivity)
  have hR := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCM hF) hpower
  have hm := averaged_firstMassBudget_factored hU0 hV0 hL hP hPL hF (by positivity)
  apply (finiteSourceBudget_square_from_mass hU0 hV0 hD hC hP0 hQ hY
    (by linarith) hE hPL hQL hR hm).trans
  have hK : 0 ≤ nonzeroKSq U V C D := by unfold nonzeroKSq; positivity
  have hpay := mul_le_mul_of_nonneg_right fixed_source_constants_payment
    (show 0 ≤ F * (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Y)) ^ 2 *
      nonzeroKSq U V C D * E by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hK) hE)
  convert hpay using 1 <;> ring

theorem fullSwitch_classical_square {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V)
    (negative opposite : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCFullSwitch D C P Q negative opposite B‖ ^ 2 ≤
      Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        (1 + Real.log (2 * Y)) ^ 2 * nonzeroKSq U V C D * columnEnergy Q B := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL : 1 ≤ U * V := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ U - 1) (by linarith : 0 ≤ V - 1)]
  have hCM : 1 ≤ averagedMassConstant := by
    have he : 1 ≤ Real.exp (301000 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    have hc := IntervalMean.averageConstant_pos
    unfold averagedMassConstant
    linarith
  have hpower : 1 ≤ (U * V) ^ (5 * IntervalMean.d) :=
    Real.one_le_rpow hL (by have hd := IntervalMean.d_pos; positivity)
  have hR := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCM hF) hpower
  have hm := averaged_firstMassBudget_factored hU0 hV0 hL hP hPL hF (by positivity)
  have hh := fullSwitch_source_square_from_mass hU hV0 hD hC hP0 hQ hY hscale
    hPL hQL negative opposite B (by linarith) hdiv hR hm
  apply hh.trans
  have hK : 0 ≤ nonzeroKSq U V C D := by unfold nonzeroKSq; positivity
  have hpay := mul_le_mul_of_nonneg_right fixed_source_constants_payment
    (show 0 ≤ F * (U * V) ^ (5 * IntervalMean.d) * (1 + Real.log (2 * Y)) ^ 2 *
      nonzeroKSq U V C D * columnEnergy Q B by
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (Real.rpow_nonneg (mul_pos hU0 hV0).le _)) (sq_nonneg _)) hK)
          (columnEnergy_nonneg Q B))
  convert hpay using 1 <;> ring

theorem physical_signed_classical_square {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V)
    (negativeH negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖sharedShortJointSignedBlock D C P Q U V negativeH negativeW B‖ ^ 2 ≤
      Threshold.spectralConstant * F * (U * V) ^ (5 * IntervalMean.d) *
        (1 + Real.log (2 * Y)) ^ 2 * nonzeroKSq U V C D *
        DITail.coefficientMass (typeISecondWindowPNats U) (typeISecondWindowPNats V)
          (sharedShortSignedWindow negativeW Q) (fun u v w => B u v w) := by
  rw [sharedShort_joint_signed_dictionary]
  apply (fullSwitch_classical_square hU hV hD hC hP hQ hY hscale hPL hQL negativeH
    (Bool.xor negativeH negativeW) _ hF hdiv).trans
  apply mul_le_mul_of_nonneg_left (jointSignedCoefficient_energy_le U V Q negativeW B)
  have hK : 0 ≤ nonzeroKSq U V C D := by
    have hU0 := zero_lt_one.trans hU
    have hV0 := zero_lt_one.trans_le hV
    unfold nonzeroKSq
    positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Threshold.spectralConstant_pos.le
    (by linarith)) (Real.rpow_nonneg (mul_pos (zero_lt_one.trans hU) (zero_lt_one.trans_le hV)).le _))
      (sq_nonneg _)) hK

end

end Erdos287.ClassicalDI.CorrectedBound
