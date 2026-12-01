import Erdos287.ClassicalDI.IntervalMean.RecursionPayments
import Erdos287.ClassicalDI.IntervalMean.Scale
import Erdos287.ClassicalDI.IntervalMean.OnceExchange

/-! The shrinking step for the actual finite interval supremum. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] d averageConstant exchangeConstant exchangeDyadicFactor recursionThreshold

set_option maxHeartbeats 1200000

theorem recursion_exchange_step {L P : ℝ} (hL : recursionThreshold ≤ L)
    (hP : 1 ≤ P) (hPL : P ≤ L) (hlow : P ≤ L ^ (1 - 2 * d))
    (hsmaller : ∀ i : Fin 18,
      intervalSup (exchangedLevel L i) (recursionWeight (exchangedLevel L i) P) P
          (recursionWeight_pos (zero_lt_one.trans_le (exchangedLevel_ge_frequency
            (recursionThreshold_pos.trans_le hL) hP hlow i).1) (zero_lt_one.trans_le hP)) ≤
        averageConstant * (exchangedLevel L i) ^ (1 + 4 * d) * P) :
    intervalSup L (recursionWeight L P) P
        (recursionWeight_pos (recursionThreshold_pos.trans_le hL) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 4 * d) * P := by
  have hL2 : 2 ≤ L := recursionThreshold_ge_two.trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY1 := recursionWeight_ge_one hL1 hP0 hPL
  have hY0 := recursionWeight_pos hL0 hP0
  have hB := averageConstant_pos
  have hC := exchangeConstant_pos
  have hA : 0 < exchangeDyadicFactor := by unfold exchangeDyadicFactor; positivity
  have hX : exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 ≤
      (averageConstant * L ^ (1 + 4 * d) * P) *
        (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ)))) := by
    apply exchangeIntervalSup_le
    intro i
    have hi := exchangedLevel_ge_frequency hL0 hP hlow i
    have hi0 := zero_lt_one.trans_le hi.1
    have hshrink := recursion_level_shrinks hL i
    have hiL : exchangedLevel L i ≤ L := by linarith
    have hYi0 := recursionWeight_pos hi0 hP0
    have hYiY := recursionWeight_mono hi0 hiL hP0
    calc
      _ ≤ (recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^ (1 / 2 : ℝ) *
          intervalSup (exchangedLevel L i) (recursionWeight (exchangedLevel L i) P) P hYi0 :=
        intervalSup_scale_of_le _ hP0 hYi0 hYiY
      _ ≤ (recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^ (1 / 2 : ℝ) *
          (averageConstant * (exchangedLevel L i) ^ (1 + 4 * d) * P) :=
        mul_le_mul_of_nonneg_left (hsmaller i) (Real.rpow_nonneg (by positivity) _)
      _ = averageConstant * ((recursionWeight L P / recursionWeight (exchangedLevel L i) P) ^
          (1 / 2 : ℝ) * (exchangedLevel L i) ^ (1 + 4 * d)) * P := by ring
      _ = averageConstant * (L ^ (1 + 4 * d) * (exchangedLevel L i / L) ^ (5 * d)) * P := by
        rw [recursion_ratio_identity hL0 hi0 hP0]
      _ ≤ averageConstant * (L ^ (1 + 4 * d) *
          (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) * P := by
        gcongr
        exact exchangedLevel_ratio_power hL0 i
      _ = _ := by ring
  have hF : 0 ≤ 1 + Real.log (2 * recursionWeight L P) := by
    have := Real.log_nonneg (show 1 ≤ 2 * recursionWeight L P by linarith)
    linarith
  have hrecursive : exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
      exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 ≤
        (averageConstant / 2) * L ^ (1 + 4 * d) * P := by
    calc
      _ ≤ exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
          ((averageConstant * L ^ (1 + 4 * d) * P) *
            (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hC.le hF)
      _ ≤ exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          ((averageConstant * L ^ (1 + 4 * d) * P) *
            (exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ))))) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (recursion_logarithmic_bound hL1 hP) hC.le)
        positivity
      _ = (exchangeConstant * (1 + 3 * Real.log (2 * L)) *
          exchangeDyadicFactor ^ (5 * d) * L ^ (-(10 * d ^ (2 : ℕ)))) *
            (averageConstant * L ^ (1 + 4 * d) * P) := by ring
      _ ≤ (1 / 2 : ℝ) * (averageConstant * L ^ (1 + 4 * d) * P) :=
        mul_le_mul_of_nonneg_right (recursion_contraction hL) (by positivity)
      _ = _ := by ring
  have honce := interval_once_exchange hL1 hP hY1
  rw [recursion_center_identity hL0 hP0] at honce
  calc
    _ ≤ exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        (((L + P + L ^ (1 - 2 * d)) * P) +
          exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0) := honce
    _ = exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
        ((L + P + L ^ (1 - 2 * d)) * P) +
        exchangeConstant * (1 + Real.log (2 * recursionWeight L P)) *
          exchangeIntervalSup (L ^ (1 - 2 * d)) (recursionWeight L P) P hY0 := by ring
    _ ≤ (averageConstant / 2) * L ^ (1 + 4 * d) * P +
        (averageConstant / 2) * L ^ (1 + 4 * d) * P :=
      add_le_add (recursion_additive_payment hL1 hP hPL) hrecursive
    _ = _ := by ring

end

end Erdos287.ClassicalDI.IntervalMean
