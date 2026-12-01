import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Columns
import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Fixed

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortProductColumn_energy_le (N H : Finset ℕ) (D J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (hscale : scale ≠ 0)
    (K : Finset ℕ) (W : Finset ℤ) (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hβ : ∀ n ∈ N, ‖β n‖ ≤ B) (hK : ∀ k ∈ K, k ≠ 0)
    (hdiv : ∀ k ∈ K, (k.divisors.card : ℝ) ≤ T) :
    (∑ k ∈ K, ∑ w ∈ W, ‖sharedShortProductColumn N H D J β τ z y scale k w‖ ^ 2) ≤
      T * B ^ 4 * ∑ p ∈ typeIISharedPairs N D,
        ((typeIISharedCollisions H J p.1 p.2).card : ℝ) := by
  have hp (k : ℕ) (hk : k ∈ K) :
      (∑ w ∈ W, ‖sharedShortProductColumn N H D J β τ z y scale k w‖ ^ 2) ≤
        T * B ^ 4 * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
          ((typeIISharedCollisions H J p.1 p.2).card : ℝ) := by
    calc
      _ ≤ ∑ w ∈ W, (k.divisors.card : ℝ) *
          ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
            ‖sharedShortDetColumn H J β τ z y p.1 p.2 scale w‖ ^ 2 := by
        apply sum_le_sum
        intro w hw
        exact primitiveProductFibre_norm_sq_le (typeIISharedPairs N D) k (hK k hk) _
      _ = (k.divisors.card : ℝ) * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
          ∑ w ∈ W, ‖sharedShortDetColumn H J β τ z y p.1 p.2 scale w‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
      _ ≤ T * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
          ∑ w ∈ W, ‖sharedShortDetColumn H J β τ z y p.1 p.2 scale w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hdiv k hk) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ T * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
          B ^ 4 * ((typeIISharedCollisions H J p.1 p.2).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hT
        apply sum_le_sum
        intro p hp
        have hpN := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
        exact sharedShortDetColumn_energy_le H J β τ z y p.1 p.2 scale hscale W B hB
          (hβ p.1 hpN.1) (hβ p.2 hpN.2)
      _ = _ := by rw [← mul_sum]; ring
  calc
    _ ≤ ∑ k ∈ K, T * B ^ 4 * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
        ((typeIISharedCollisions H J p.1 p.2).card : ℝ) := sum_le_sum hp
    _ = T * B ^ 4 * ∑ p ∈ (typeIISharedPairs N D).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 ∈ K),
        ((typeIISharedCollisions H J p.1 p.2).card : ℝ) := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_eq_sum_filter (typeIISharedPairs N D) K (fun p : ℕ × ℕ ↦ p.1 * p.2) _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ ↦ Nat.cast_nonneg _))
      (mul_nonneg hT (by positivity))

theorem sharedShortPairs_subset_of_dvd (N : Finset ℕ) (D d : ℕ) (hd : d ∣ D) :
    typeIISharedPairs N D ⊆ typeIISharedPairs N d := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, Nat.ModEq.of_dvd hd (mem_filter.mp hp).2⟩

theorem sharedShortProductColumn_collisionCount_le (N H : Finset ℕ) (D t J : ℕ)
    (hD : t * J ∣ D) (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (hscale : scale ≠ 0)
    (K : Finset ℕ) (W : Finset ℤ) (B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hβ : ∀ n ∈ N, ‖β n‖ ≤ B) (hK : ∀ k ∈ K, k ≠ 0)
    (hdiv : ∀ k ∈ K, (k.divisors.card : ℝ) ≤ T) :
    (∑ k ∈ K, ∑ w ∈ W, ‖sharedShortProductColumn N H D J β τ z y scale k w‖ ^ 2) ≤
      T * B ^ 4 * (typeIISharedCollisionCount N H t J : ℝ) := by
  apply (sharedShortProductColumn_energy_le N H D J β τ z y scale hscale K W B T hB hT hβ hK hdiv).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hT (by positivity))
  simp only [typeIISharedCollisionCount, Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg (sharedShortPairs_subset_of_dvd N D (t * J) hD)
    (fun p _ _ ↦ Nat.cast_nonneg _)

end

end Erdos287.PairPrimeMoment
