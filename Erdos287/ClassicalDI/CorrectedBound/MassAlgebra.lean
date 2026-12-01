import Erdos287.ClassicalDI.CorrectedBound.AverageScale
import Erdos287.ClassicalDI.IntervalMean.Constants

namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open IntervalMean

def averagedMassConstant : ℝ := 16 * Real.exp 301000 + 32 * averageConstant

theorem averagedMassConstant_pos : 0 < averagedMassConstant := by
  unfold averagedMassConstant
  have hc := averageConstant_pos
  positivity

theorem scaled_level_power {L k : ℝ} (hL : 0 ≤ L) (hk : 1 ≤ k) :
    (k * L) ^ (1 + 5 * d) ≤ k ^ (2 : ℕ) * L ^ (1 + 5 * d) := by
  rw [Real.mul_rpow (by linarith : 0 ≤ k) hL]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL _)
  calc
    _ ≤ k ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num [d])
    _ = _ := Real.rpow_ofNat _ _

theorem firstMassBudget_of_three_intervals {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 0 < P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F)
    (hZ : 0 < (U * V) ^ 2 / P)
    (h₁ : intervalSup (U * V) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (U * V) ^ (1 + 5 * d) * P)
    (h₂ : intervalSup (2 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (2 * (U * V)) ^ (1 + 5 * d) * P)
    (h₃ : intervalSup (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (4 * (U * V)) ^ (1 + 5 * d) * P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      averagedMassConstant * F * (U * V) ^ (1 + 5 * d) * P := by
  have hc := averageConstant_pos
  have hLP : U * V ≤ (U * V) ^ (1 + 5 * d) := by
    calc
      _ = (U * V) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  have hreg : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤
      16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * d) * P := by
    have hr := (div_le_one (mul_pos hU hV)).mpr hPL
    calc
      _ ≤ 16 * Real.exp 301000 * (U * V) * P := by
        have hh := mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (1 : ℝ)) hr)
          (show 0 ≤ 8 * Real.exp 301000 * (U * V) * P by positivity)
        convert hh using 1 <;> ring
      _ ≤ 16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * d) * P := by
        have hh := mul_le_mul hF hLP (mul_pos hU hV).le (by linarith : 0 ≤ F)
        simp only [one_mul] at hh
        nlinarith [mul_nonneg (show 0 ≤ 16 * Real.exp 301000 by positivity) hP.le,
          mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * Real.exp 301000 * P by positivity)]
  have htwo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 2))
      averageConstant_pos.le) hP.le
  have hfour := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 4))
      averageConstant_pos.le) hP.le
  have hsum : intervalSup (U * V) ((U * V) ^ 2 / P) P hZ +
      intervalSup (2 * (U * V)) ((U * V) ^ 2 / P) P hZ +
      intervalSup (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
        32 * averageConstant * (U * V) ^ (1 + 5 * d) * P := by
    have hh := add_le_add (add_le_add h₁ (h₂.trans htwo)) (h₃.trans hfour)
    have hn : 0 ≤ averageConstant * (U * V) ^ (1 + 5 * d) * P := by positivity
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
      show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] at hh
    nlinarith
  have hh := add_le_add hreg (mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ F))
  convert hh using 1 <;> simp only [firstMassBudget, averagedMassConstant] <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
