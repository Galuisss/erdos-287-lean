import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.ShortWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions
open scoped Classical

theorem typeIIShared_aux_gcd_weighted_sum_bound {ι : Type*} (R : Region ι)
    (L : Index → Finset (LabelRole → ℕ)) (c : Index → (LabelRole → ℕ) → ℂ)
    (β : ℕ → ℂ) (Y : ℝ) {K B : ℝ} (hK : 0 ≤ K)
    (hβ : ∀ z ∈ R.domain, ‖β z.2.2.1 * star (β z.2.2.2)‖ ≤ K * R.indexWeight z)
    (hbound : (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
      (fun d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)),
        ‖c z d‖ * R.indexWeight z) ≤ B) :
    (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
      (fun d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)),
        ‖(β z.2.2.1 * star (β z.2.2.2)) * c z d‖) ≤ K * B := by
  calc
    _ ≤ ∑ z ∈ R.domain, ∑ d ∈ (L z).filter
        (fun d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)),
          K * (‖c z d‖ * R.indexWeight z) := by
      apply sum_le_sum
      intro z hz
      apply sum_le_sum
      intro d hd
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hβ z hz) (norm_nonneg _)).trans_eq (by ring)
    _ = K * (∑ z ∈ R.domain, ∑ d ∈ (L z).filter
        (fun d => Y < (Nat.gcd (d (false, false)) (d (true, false)) : ℝ)),
          ‖c z d‖ * R.indexWeight z) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hK

end
end Erdos287.PairPrimeMoment
