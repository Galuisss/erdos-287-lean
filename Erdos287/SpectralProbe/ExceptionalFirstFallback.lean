import Erdos287.SpectralProbe.ExceptionalEnvelope

/-! The actual fixed-level endpoint used after the first modulus exchange. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false

theorem exceptional_first_exchange_fallback {L P : ℝ} (hL : 1 ≤ L) (hP : 0 < P)
    (hPL : P ≤ L ^ (25 / 32 : ℝ)) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    exceptionalDyadicTwistSup (L ^ (25 / 32 : ℝ)) U (L ^ (57 / 32 : ℝ) / P) I a hn0 ≤
      100000000000000 * L * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hC : 0 < L ^ (25 / 32 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hY : 0 < L ^ (57 / 32 : ℝ) / P := div_pos (Real.rpow_pos_of_pos hL0 _) hP
  have he : (L ^ (57 / 32 : ℝ) / P) * P / L ^ (25 / 32 : ℝ) = L := by
    rw [div_mul_cancel₀ _ hP.ne', ← Real.rpow_sub hL0]
    norm_num
  have hpow : L ^ (25 / 32 : ℝ) * L ^ (7 / 32 : ℝ) = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hs := exceptionalDyadicTwistSup_fixed_bound hC U hU I a hP hY hn0 hnP
  rw [he, max_eq_right hL] at hs
  have hsum : (2 : ℝ) ^ 17 * L ^ (25 / 32 : ℝ) + P ≤
      ((2 : ℝ) ^ 17 + 1) * L ^ (25 / 32 : ℝ) := by nlinarith
  have hA : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg ‖a n‖)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 200000000))
      (Real.rpow_nonneg hL0.le (7 / 32 : ℝ))) hA
  have hconst : (200000000 : ℝ) * ((2 : ℝ) ^ 17 + 1) ≤ 100000000000000 := by norm_num
  calc
    _ ≤ 200000000 * ((2 : ℝ) ^ 17 * L ^ (25 / 32 : ℝ) + P) * L ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := hs
    _ ≤ 200000000 * (((2 : ℝ) ^ 17 + 1) * L ^ (25 / 32 : ℝ)) * L ^ (7 / 32 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := hh
    _ = (200000000 * ((2 : ℝ) ^ 17 + 1)) * L * ∑ n ∈ I, ‖a n‖ ^ 2 := by
      calc
        _ = (200000000 * ((2 : ℝ) ^ 17 + 1)) * (L ^ (25 / 32 : ℝ) * L ^ (7 / 32 : ℝ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by ring
        _ = _ := by rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hL0.le) hA

end
end Erdos287.SpectralProbe
