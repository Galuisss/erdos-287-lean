module

public import Erdos287.SpectralProbe.ExceptionalBalance

/-! Allocation of one exceptional growth factor to the actual fixed-level sieve weight. -/

@[expose] public section

namespace Erdos287.SpectralProbe

lemma exceptional_single_growth_balance {N P Y r θ : ℝ} (hN : 0 < N) (hP : 0 < P) (hY : 0 < Y)
    (hr : 0 ≤ r) (hrθ : r ≤ θ) :
    Y ^ (2 * r) ≤ (max 1 (Y * P / N)) ^ (2 * θ) * (max 1 (N / P)) ^ (2 * r) := by
  let A := max 1 (N / P)
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hratio : Y / A ≤ Y * P / N := by
    have hh := div_le_div_of_nonneg_left hY.le (div_pos hN hP) (le_max_right 1 (N / P))
    convert hh using 1 <;> field_simp
  have hbound : (Y / A) ^ (2 * r) ≤ (max 1 (Y * P / N)) ^ (2 * θ) :=
    (Real.rpow_le_rpow (div_nonneg hY.le hA.le) (hratio.trans (le_max_right _ _)) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith))
  have heq : (Y / A) ^ (2 * r) * A ^ (2 * r) = Y ^ (2 * r) := by
    rw [← Real.mul_rpow (div_nonneg hY.le hA.le) hA.le, div_mul_cancel₀ Y hA.ne']
  rw [← heq]
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hA.le _)

end Erdos287.SpectralProbe
