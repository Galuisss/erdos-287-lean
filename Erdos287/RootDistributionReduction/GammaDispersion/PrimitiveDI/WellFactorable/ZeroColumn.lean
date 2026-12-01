import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Columns
import Erdos287.RootDistributionReduction.TypeIISharedShort.Energy.Zero

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShortDetColumn_zero_norm_le (H : Finset ℕ) (J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (n n' : ℕ) (scale : ℤ) (hscale : scale ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hn : ‖β n‖ ≤ B) (hn' : ‖β n'‖ ≤ B) :
    ‖sharedShortDetColumn H J β τ z y n n' scale 0‖ ≤
      B ^ 2 * ((typeIFirstLineFibre H n n' 0).card : ℝ) := by
  let S := finiteFrequencyFibre (typeIISharedPairs H J)
    (fun p : ℕ × ℕ ↦ scale * typeIISharedDeterminant n n' p) 0
  have hs : S ⊆ typeIFirstLineFibre H n n' 0 := by
    intro p hp
    have hdet : typeIISharedDeterminant n n' p = 0 :=
      (mul_eq_zero.mp (mem_filter.mp hp).2).resolve_left hscale
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1, hdet⟩
  calc
    _ ≤ ∑ p ∈ S, ‖sharedShortPairWeight β τ z y n n' p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, B ^ 2 := by
      apply sum_le_sum
      intro p hp
      simp only [sharedShortPairWeight, norm_mul, norm_star, sharedShortFourierColumn_norm]
      exact (mul_le_mul hn hn' (norm_nonneg _) hB).trans_eq (pow_two B).symm
    _ = B ^ 2 * (S.card : ℝ) := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hs) (sq_nonneg _)

theorem sharedShortProductColumn_zero_norm_sum_le (N H : Finset ℕ) (D J : ℕ)
    (β : ℕ → ℂ) (τ z y : ℝ) (scale : ℤ) (hscale : scale ≠ 0)
    (K : Finset ℕ) (B : ℝ) (hB : 0 ≤ B) (hβ : ∀ n ∈ N, ‖β n‖ ≤ B) :
    (∑ k ∈ K, ‖sharedShortProductColumn N H D J β τ z y scale k 0‖) ≤
      B ^ 2 * (typeIISharedZeroCount N H : ℝ) := by
  have hk (k : ℕ) : ‖sharedShortProductColumn N H D J β τ z y scale k 0‖ ≤
      B ^ 2 * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
        ((typeIFirstLineFibre H p.1 p.2 0).card : ℝ) := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpN := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact sharedShortDetColumn_zero_norm_le H J β τ z y p.1 p.2 scale hscale B hB
      (hβ p.1 hpN.1) (hβ p.2 hpN.2)
  calc
    _ ≤ ∑ k ∈ K, B ^ 2 * ∑ p ∈ primitiveProductFibre (typeIISharedPairs N D) k,
        ((typeIFirstLineFibre H p.1 p.2 0).card : ℝ) := sum_le_sum (fun k _ ↦ hk k)
    _ = B ^ 2 * ∑ p ∈ (typeIISharedPairs N D).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 ∈ K),
        ((typeIFirstLineFibre H p.1 p.2 0).card : ℝ) := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_eq_sum_filter (typeIISharedPairs N D) K (fun p : ℕ × ℕ ↦ p.1 * p.2) _
    _ ≤ B ^ 2 * ∑ p ∈ N ×ˢ N, ((typeIFirstLineFibre H p.1 p.2 0).card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        (fun p _ _ ↦ Nat.cast_nonneg _)
    _ = _ := by simp only [typeIISharedZeroCount, Nat.cast_sum]

end

end Erdos287.PairPrimeMoment
