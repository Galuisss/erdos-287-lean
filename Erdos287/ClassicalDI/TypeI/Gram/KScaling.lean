import Erdos287.ClassicalDI.TypeI.Gram.KMonotone

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open CorrectedBound

theorem correctedKSq_scale {U V W C D L : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 1 ≤ L) :
    correctedKSq (L * U) (L * V) (L * W) (L * C) (L * D) ≤
      L ^ (6 : ℕ) * correctedKSq U V W C D := by
  have hL0 : 0 ≤ L := by linarith
  have hL2 : L ≤ L ^ (2 : ℕ) := by nlinarith
  have hsum : L * U * (L * V) + L * W ≤ L ^ 2 * (U * V + W) := by
    nlinarith only [mul_le_mul_of_nonneg_right hL2 hW]
  have hfree : L * C + L * D * (L * U) ≤ L ^ 2 * (C + D * U) := by
    nlinarith only [mul_le_mul_of_nonneg_right hL2 hC]
  have hrad : 0 ≤ (U * V + W) * U := by positivity
  have hroot : Real.sqrt ((L * U * (L * V) + L * W) * (L * U)) ≤
      L ^ 2 * Real.sqrt ((U * V + W) * U) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hrad]
    have hh := mul_le_mul_of_nonneg_right hsum (mul_nonneg hL0 hU)
    have hh' := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL (by norm_num : (3 : ℕ) ≤ 4)) hrad
    calc
      _ ≤ L ^ 2 * (U * V + W) * (L * U) := hh
      _ = L ^ 3 * ((U * V + W) * U) := by ring
      _ ≤ L ^ 4 * ((U * V + W) * U) := hh'
      _ = _ := by ring
  have hfirst : (L * C) * (L * V) * (L * U * (L * V) + L * W) *
      (L * C + L * D * (L * U)) ≤ L ^ 6 * (C * V * (U * V + W) * (C + D * U)) := by
    calc
      _ = (L ^ 2 * C * V) * (L * U * (L * V) + L * W) * (L * C + L * D * (L * U)) := by ring
      _ ≤ (L ^ 2 * C * V) * (L ^ 2 * (U * V + W)) * (L ^ 2 * (C + D * U)) := by gcongr
      _ = _ := by ring
  have hsecond : (L * C) ^ 2 * (L * D) * (L * V) *
      Real.sqrt ((L * U * (L * V) + L * W) * (L * U)) ≤
      L ^ 6 * (C ^ 2 * D * V * Real.sqrt ((U * V + W) * U)) := by
    calc
      _ = (L ^ 4 * C ^ 2 * D * V) * Real.sqrt ((L * U * (L * V) + L * W) * (L * U)) := by ring
      _ ≤ (L ^ 4 * C ^ 2 * D * V) * (L ^ 2 * Real.sqrt ((U * V + W) * U)) := by gcongr
      _ = _ := by ring
  have hthird : (L * D) ^ 2 * (L * W) * (L * U) ≤ L ^ 6 * (D ^ 2 * W * U) := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num : (4 : ℕ) ≤ 6))
      (show 0 ≤ D ^ 2 * W * U by positivity)
    convert hh using 1 <;> ring
  unfold correctedKSq
  convert add_le_add (add_le_add hfirst hsecond) hthird using 1 <;> ring

end

end Erdos287.ClassicalDI.TypeI.Gram
