import Erdos287.Selberg.Threshold

/-! The actual expanded small-prime weight has level `N^(10^-8)`. -/

namespace Erdos287.Selberg

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem smallPrimeLevel_sq_le {N : ℝ} (hN : 0 < N) :
    ((smallPrimeLevel N ^ 2 : ℕ) : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 8) := by
  have hf : (smallPrimeLevel N : ℝ) ≤ N ^ (1 / (2 * (10 : ℝ) ^ 8)) :=
    Nat.floor_le (Real.rpow_nonneg hN.le _)
  calc
    _ = (smallPrimeLevel N : ℝ) ^ 2 := by norm_cast
    _ ≤ (N ^ (1 / (2 * (10 : ℝ) ^ 8))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hf _
    _ = N ^ (1 / (10 : ℝ) ^ 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      congr 1
      norm_num

theorem smallPrimeExpanded_support_M26 (S : BoundingSieve) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℕ}
    (hd : expandedCoefficient S (smallPrimeLevel N) d ≠ 0) :
    d ∣ S.prodPrimes ∧ (d : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 8) := by
  obtain ⟨hdP, hdR⟩ := expandedCoefficient_support S hd
  exact ⟨hdP, (by exact_mod_cast hdR : (d : ℝ) ≤ (smallPrimeLevel N ^ 2 : ℕ)).trans
    (smallPrimeLevel_sq_le (pos_of_M26_quarter_le hN))⟩

end

end Erdos287.Selberg
