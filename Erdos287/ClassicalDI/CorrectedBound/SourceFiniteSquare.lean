import Erdos287.ClassicalDI.CorrectedBound.SourceKSquare

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory PairPrimeMoment DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def fullSourceSquareConstant : ℝ :=
  8 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant

theorem fixedSourceCost_zero (P₀ P : ℝ) :
    fixedSourceCost 0 P₀ P = Real.exp 1000000 * naturalGain P₀ P := by
  simp only [fixedSourceCost, naturalSourceGain, naturalGain, abs_zero, add_zero,
    one_pow, one_mul]

theorem fullSwitch_source_square_from_mass {U V D C P Q Y F R : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hPL : P ≤ U * V) (hQL : Q ≤ U * V)
    (negative opposite : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (hR : 1 ≤ R)
    (hmass : firstMassBudget U V P ((U * V) ^ 2 / P) F (by positivity) ≤
      R * (U * V) * P) :
    ‖typeISecondCFullSwitch D C P Q negative opposite B‖ ^ 2 ≤
      fullSourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
        nonzeroKSq U V C D * columnEnergy Q B := by
  let E := columnEnergy Q B
  let G := sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F E (by positivity)
  let K := 2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P
  let A := sourceSquareConstant * R * (1 + Real.log (2 * Y)) ^ 2 *
    classicalGain (U * V) V (C / (2 * Real.pi)) ^ 2 * D ^ 2 * U ^ 2 * (V * P) * E
  let S := 4 * Real.pi ^ 4 * (Real.exp 1000000) ^ 2 * sourceSquareConstant *
    R * (1 + Real.log (2 * Y)) ^ 2 * E
  have hE : 0 ≤ E := columnEnergy_nonneg Q B
  have hs := fullSwitch_source_bound hU hV hD hC hP hQ hY hscale negative opposite B hF hdiv
  have hs' : ‖typeISecondCFullSwitch D C P Q negative opposite B‖ ^ 2 ≤ (K * G) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hG : G ^ 2 ≤ A := source_square_from_mass (zero_lt_one.trans hU) hV hP hQ
    hD.le (typeISecondCSource_window_one hY) hF hE hPL hQL hR (by positivity) hmass
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) sourceSquareConstant_pos.le) (by linarith))
        (sq_nonneg _)) hE
  calc
    _ ≤ (K * G) ^ 2 := hs'
    _ = K ^ 2 * G ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * A := mul_le_mul_of_nonneg_left hG (sq_nonneg K)
    _ = S * (D * U * Real.sqrt (V * P) * naturalGain (2 * V * C / D) P *
        classicalGain (U * V) V (C / (2 * Real.pi))) ^ 2 := by
      dsimp only [K, A, S]
      rw [fixedSourceCost_zero]
      simp only [mul_pow, Real.sq_sqrt (mul_pos hV hP).le]
      ring
    _ ≤ S * (2 * nonzeroKSq U V C D) := mul_le_mul_of_nonneg_left
      (natural_physical_prefactor_sq_le (zero_lt_one.trans hU) hV hP hC hD) hS
    _ = _ := by dsimp only [S, E, fullSourceSquareConstant]; ring

end

end Erdos287.ClassicalDI.CorrectedBound
