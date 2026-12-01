import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.OverlapEnumeration
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossQuotientLabels

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

theorem Region.enumerated_label_sum_le {ι : Type*} (R : Region ι) (T : Finset OverlapIndex)
    (hT : ∀ t ∈ T, t.2 ∈ R.domain) (J : ℕ)
    (L : OverlapIndex → Finset (LabelRole → ℕ))
    (hL : ∀ t ∈ T, ∀ d ∈ L t, ∀ r, d r ∣ R.labelValue t.2 r ∧ Squarefree (d r))
    (c : OverlapIndex → (LabelRole → ℕ) → ℂ)
    (hc : ∀ t ∈ T, ∀ d ∈ L t, ‖c t d‖ ≤ ∏ r, ((d r).divisors.card : ℝ) ^ J)
    (F : OverlapIndex → (LabelRole → ℕ) → Prop) [∀ t, DecidablePred (F t)] :
    (∑ t ∈ T, ∑ d ∈ (L t).filter (F t), ‖c t d‖ * R.indexWeight t.2) ≤
      ∑ t ∈ T, R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ (R.exponent + J + 1) := by
  apply Finset.sum_le_sum
  intro t ht
  calc
    _ ≤ ∑ d ∈ L t, ‖c t d‖ * R.indexWeight t.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg (norm_nonneg _) (R.weight_nonneg _ _ _ _))
    _ = (∑ d ∈ L t, ‖c t d‖) * R.indexWeight t.2 := (Finset.sum_mul _ _ _).symm
    _ ≤ R.baseWeight t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ^ (J + 1) * R.indexWeight t.2 :=
      mul_le_mul_of_nonneg_right (R.label_mass_bound (hT t ht) J (L t) (hL t ht) (c t) (hc t ht))
        (R.weight_nonneg _ _ _ _)
    _ = _ := by
      unfold Region.indexWeight Region.weight
      rw [← pow_add]
      congr 1
      omega

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
