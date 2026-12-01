import Erdos287.ClassicalDI.IntervalMean.RecursionStep

/-! Strong induction on the natural ceiling of the actual modulus scale. -/

namespace Erdos287.ClassicalDI.IntervalMean

noncomputable section

attribute [local irreducible] d epsilon initialConstant averageConstant recursionThreshold

set_option maxHeartbeats 1200000

theorem interval_preliminary_bound_of_initial
    (hinitial : ∀ {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y),
      intervalSup L Y P (zero_lt_one.trans_le hY) ≤
        initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y))
    {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    intervalSup L (recursionWeight L P) P
        (recursionWeight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
      averageConstant * L ^ (1 + 4 * d) * P := by
  have aux : ∀ n : ℕ, ∀ (L P : ℝ), ⌈L⌉₊ = n → ∀ (hL : 1 ≤ L) (hP : 1 ≤ P), P ≤ L →
      intervalSup L (recursionWeight L P) P
          (recursionWeight_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le hP)) ≤
        averageConstant * L ^ (1 + 4 * d) * P := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L P hn hL hP hPL
      have hL0 := zero_lt_one.trans_le hL
      have hP0 := zero_lt_one.trans_le hP
      have hY0 := recursionWeight_pos hL0 hP0
      have hY1 := recursionWeight_ge_one hL hP0 hPL
      have hhalf : (averageConstant / 2) * L ^ (1 + 4 * d) * P ≤
          averageConstant * L ^ (1 + 4 * d) * P := by
        gcongr
        have := averageConstant_pos
        linarith
      by_cases hsmall : L ≤ recursionThreshold
      · exact (hinitial hL hP hY1).trans
          ((initial_small_scale_payment hL hP hPL hY0.le
            (recursionWeight_le_square hL hP) hsmall).trans hhalf)
      have hlarge := le_of_not_ge hsmall
      by_cases hhigh : L ^ (1 - 2 * d) ≤ P
      · exact (hinitial hL hP hY1).trans
          ((initial_high_frequency_payment hL hP hPL hY0.le
            (recursionWeight_le_level_of_high hL0 hP0 hhigh)).trans hhalf)
      have hlow : P ≤ L ^ (1 - 2 * d) := (lt_of_not_ge hhigh).le
      apply recursion_exchange_step hlarge hP hPL hlow
      intro i
      have hi := exchangedLevel_ge_frequency hL0 hP hlow i
      have hL2 : 2 ≤ L := recursionThreshold_ge_two.trans hlarge
      have hdec : ⌈exchangedLevel L i⌉₊ < n := by
        rw [← hn]
        exact ceil_rank_decreases hL2 (by linarith) (recursion_level_shrinks hlarge i)
      exact ih _ hdec _ _ rfl hi.1 hP hi.2
  exact aux ⌈L⌉₊ L P rfl hL hP hPL

theorem interval_average_bound_of_initial
    (hinitial : ∀ {L P Y : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hY : 1 ≤ Y),
      intervalSup L Y P (zero_lt_one.trans_le hY) ≤
        initialConstant * (2 * L * P * Y) ^ epsilon * P * (L + P + Y))
    {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hPL : P ≤ L) :
    intervalSup L (L ^ (2 : ℕ) / P) P (by positivity) ≤
      averageConstant * L ^ (1 + 5 * d) * P := by
  have hL0 := zero_lt_one.trans_le hL
  have hP0 := zero_lt_one.trans_le hP
  have hY0 := recursionWeight_pos hL0 hP0
  have hYle : recursionWeight L P ≤ L ^ (2 : ℕ) / P := by
    apply div_le_div_of_nonneg_right _ hP0.le
    have hp := Real.rpow_le_rpow_of_exponent_le hL (show 2 - 2 * d ≤ (2 : ℝ) by
      have := d_pos
      linarith)
    simpa only [Real.rpow_two] using hp
  have hratio : (L ^ (2 : ℕ) / P) / recursionWeight L P = L ^ (2 * d) := by
    have hpow : L ^ (2 : ℕ) = L ^ (2 - 2 * d) * L ^ (2 * d) := by
      calc
        _ = L ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
        _ = L ^ ((2 - 2 * d) + 2 * d) := by congr 1; ring
        _ = _ := Real.rpow_add hL0 _ _
    unfold recursionWeight
    rw [hpow]
    field_simp
  have hsqrt : ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) = L ^ d := by
    rw [hratio, ← Real.rpow_mul hL0.le, show (2 * d) * (1 / 2 : ℝ) = d by ring]
  calc
    _ ≤ ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) *
        intervalSup L (recursionWeight L P) P hY0 :=
      intervalSup_scale_of_le L hP0 hY0 hYle
    _ ≤ ((L ^ (2 : ℕ) / P) / recursionWeight L P) ^ (1 / 2 : ℝ) *
        (averageConstant * L ^ (1 + 4 * d) * P) :=
      mul_le_mul_of_nonneg_left (interval_preliminary_bound_of_initial hinitial hL hP hPL)
        (Real.rpow_nonneg (by positivity) _)
    _ = averageConstant * (L ^ d * L ^ (1 + 4 * d)) * P := by rw [hsqrt]; ring
    _ = averageConstant * L ^ (d + (1 + 4 * d)) * P := by rw [← Real.rpow_add hL0]
    _ = _ := by congr 2; ring

end

end Erdos287.ClassicalDI.IntervalMean
