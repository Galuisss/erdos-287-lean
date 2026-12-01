import Erdos287.AffineDivisorMean.TwoColumns

/-! Recovering the dispersion scale from the actual outer finite intervals. -/

namespace Erdos287.AffineDivisorMean

theorem two_column_scale_factor (M L U : ℕ) {M₀ S V : ℝ}
    (hM₀ : 0 ≤ M₀) (hS : 0 < S) (_hV : 0 ≤ V)
    (hM : (M : ℝ) ≤ 8 * M₀) (hU : (U : ℝ) ≤ 8 * S) (hL : S / 4 ≤ L) :
    64 * V ^ 2 * (((M : ℝ) * U) / (L : ℝ) ^ 2) ≤ 65536 * (M₀ * V ^ 2 / S) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hLSq : (S / 4) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  calc
    _ ≤ 64 * V ^ 2 * (((8 * M₀) * (8 * S)) / (S / 4) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul hM hU (Nat.cast_nonneg U) (by positivity)) (by positivity) hLSq
    _ = _ := by field_simp; ring

end Erdos287.AffineDivisorMean
