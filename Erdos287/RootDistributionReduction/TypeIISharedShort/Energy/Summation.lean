import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Fixed
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIISharedCollisionCount_sum (N H : Finset ℕ) (J V Y K : ℕ)
    (hJ : 0 < J) (hV : 0 < V)
    (hN : N ⊆ Ico V (2 * V)) (hH : H ⊆ Icc 1 Y)
    (D : ℝ) (hD : 0 ≤ D) (hdiv : ∀ n ∈ N, (n.divisors.card : ℝ) ≤ D) :
    (∑ t ∈ Icc 1 K, (typeIISharedCollisionCount N H t J : ℝ)) ≤
      ((Y : ℝ) ^ 2 / J + Y) * ((V : ℝ) ^ 2 / J * (1 + Real.log K) +
        (K : ℝ) * V + 2 * D * K * V * Y) := by
  let C : ℝ := (Y : ℝ) ^ 2 / J + Y
  have hh : (∑ t ∈ Icc 1 K, (t : ℝ)⁻¹) ≤ 1 + Real.log K := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log K
  calc
    _ ≤ ∑ t ∈ Icc 1 K,
        C * ((V : ℝ) ^ 2 / ((t : ℝ) * J) + V + 2 * D * V * Y) := by
      apply sum_le_sum
      intro t ht
      exact typeIISharedCollisionCount_fixed N H t J V Y (mem_Icc.mp ht).1
        hJ hV hN hH D hD hdiv
    _ = C * ((V : ℝ) ^ 2 / J * (∑ t ∈ Icc 1 K, (t : ℝ)⁻¹) +
        (K : ℝ) * V + 2 * D * K * V * Y) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      simp_rw [show ∀ t : ℕ,
          (V : ℝ) ^ 2 * ((J : ℝ)⁻¹ * (t : ℝ)⁻¹) + V + 2 * D * V * Y =
            ((V : ℝ) ^ 2 * (J : ℝ)⁻¹) * (t : ℝ)⁻¹ +
              ((V : ℝ) + 2 * D * V * Y) by intro t; ring]
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        Nat.cast_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ C by dsimp [C]; positivity)
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl) le_rfl

end
end Erdos287.PairPrimeMoment
