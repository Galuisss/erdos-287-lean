module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exact rational powers in the two successive exceptional-spectrum modulus exchanges. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

lemma second_exchange_length_admissible {L L' P : ℝ} (hL : 1 ≤ L)
    (hP : P ≤ L ^ (375 / 512 : ℝ)) (hL' : L ^ (15 / 16 : ℝ) ≤ L') :
    P ≤ L' ^ (25 / 32 : ℝ) := by
  have hL0 : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans hL
  calc
    P ≤ L ^ (375 / 512 : ℝ) := hP
    _ = (L ^ (15 / 16 : ℝ)) ^ (25 / 32 : ℝ) := by
      rw [← Real.rpow_mul hL0]
      norm_num
    _ ≤ L' ^ (25 / 32 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hL0 _) hL' (by norm_num)

lemma second_exchange_weight_ratio {L L' P : ℝ} (hL : 1 ≤ L) (hP : 0 < P)
    (hL' : L ^ (15 / 16 : ℝ) ≤ L') :
    (L ^ (31 / 16 : ℝ) / P) / (L' ^ (57 / 32 : ℝ) / P) ≤
      L ^ (137 / 512 : ℝ) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hL'0 : 0 < L' := (Real.rpow_pos_of_pos hL0 _).trans_le hL'
  have hden : L ^ (855 / 512 : ℝ) ≤ L' ^ (57 / 32 : ℝ) := by
    calc
      _ = (L ^ (15 / 16 : ℝ)) ^ (57 / 32 : ℝ) := by
        rw [← Real.rpow_mul hL0.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hL' (by norm_num)
  calc
    _ = L ^ (31 / 16 : ℝ) / L' ^ (57 / 32 : ℝ) := by field_simp
    _ ≤ L ^ (31 / 16 : ℝ) / L ^ (855 / 512 : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) (Real.rpow_pos_of_pos hL0 _) hden
    _ = _ := by rw [← Real.rpow_sub hL0]; norm_num

lemma second_exchange_combined_power {L : ℝ} (hL : 0 < L) :
    L ^ (15 / 16 : ℝ) * (L ^ (137 / 512 : ℝ)) ^ (7 / 32 : ℝ) =
      L ^ (1 - 65 / 16384 : ℝ) := by
  rw [← Real.rpow_mul hL.le, ← Real.rpow_add hL]
  norm_num

lemma second_exchange_power_saving {L : ℝ} (hL : 1 ≤ L) :
    L ^ (15 / 16 : ℝ) * (L ^ (137 / 512 : ℝ)) ^ (7 / 32 : ℝ) ≤ L := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [second_exchange_combined_power hL0]
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 - 65 / 16384 : ℝ) ≤ 1))

end
end Erdos287.SpectralProbe
