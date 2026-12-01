import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.Weighted

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions
open scoped Classical

theorem typeIIShared_masked_weighted_sum_bound {ι : Type*} (R : Region ι)
    (L : Index → Finset (LabelRole → ℕ)) (c : Index → (LabelRole → ℕ) → ℂ)
    (β : ℕ → ℂ) (mask : Index → (LabelRole → ℕ) → Prop)
    {K B : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ z ∈ R.domain, ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K * R.indexWeight z)
    (hbound : (∑ z ∈ R.domain, ∑ d ∈ L z,
      if mask z d then ‖c z d‖ * R.indexWeight z else 0) ≤ B) :
    (∑ z ∈ R.domain, ∑ d ∈ L z,
      if mask z d then ‖(β z.2.2.1 * star (β z.2.2.2)) * c z d‖ else 0) ≤ K * B := by
  calc
    _ ≤ ∑ z ∈ R.domain, ∑ d ∈ L z,
        K * (if mask z d then ‖c z d‖ * R.indexWeight z else 0) := by
      apply sum_le_sum
      intro z hz
      apply sum_le_sum
      intro d hd
      by_cases hm : mask z d
      · simp only [hm, ite_true]
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hβ z hz) (norm_nonneg (c z d))).trans_eq (by ring)
      · simp only [hm, ite_false, mul_zero, le_refl]
    _ = K * (∑ z ∈ R.domain, ∑ d ∈ L z,
        if mask z d then ‖c z d‖ * R.indexWeight z else 0) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hK

end
end Erdos287.PairPrimeMoment
