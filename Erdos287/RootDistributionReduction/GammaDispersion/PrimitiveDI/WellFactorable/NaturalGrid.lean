import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.Assembly.Windows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem sharedShort_nat_grid_positive_filter {E : Type*} [AddCommMonoid E]
    (U V : Finset ℕ) (W : Finset ℤ) (F : ℕ → ℕ → ℤ → E)
    (hF : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, F u v w ≠ 0 → 0 < u ∧ 0 < v) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, F u v w) =
      ∑ u ∈ U.filter (0 < ·), ∑ v ∈ V.filter (0 < ·), ∑ w ∈ W, F u v w := by
  symm
  have he := sum_subset
    (product_subset_product (filter_subset (0 < ·) U) (product_subset_product (filter_subset (0 < ·) V) (Subset.refl W)))
    (f := fun p : ℕ × (ℕ × ℤ) ↦ F p.1 p.2.1 p.2.2) (by
      intro p hp hnot
      by_contra hne
      obtain ⟨hu, hrest⟩ := mem_product.mp hp
      obtain ⟨hv, hw⟩ := mem_product.mp hrest
      obtain ⟨hu0, hv0⟩ := hF _ hu _ hv _ hw hne
      exact hnot (mem_product.mpr ⟨mem_filter.mpr ⟨hu, hu0⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨hv, hv0⟩, hw⟩⟩))
  simpa only [sum_product] using he

theorem sharedShort_pnat_grid_sum {E : Type*} [AddCommMonoid E]
    (U V : Finset ℕ) (W : Finset ℤ) (hU : ∀ u ∈ U, 0 < u) (hV : ∀ v ∈ V, 0 < v)
    (F : ℕ → ℕ → ℤ → E) :
    (∑ u ∈ (U.subtype (0 < ·) : Finset ℕ+), ∑ v ∈ (V.subtype (0 < ·) : Finset ℕ+), ∑ w ∈ W, F u v w) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, F u v w := by
  calc
    _ = ∑ u ∈ U, ∑ v ∈ (V.subtype (0 < ·) : Finset ℕ+), ∑ w ∈ W, F u v w := by
      exact sum_subtype_of_mem (fun u : ℕ ↦ ∑ v ∈ (V.subtype (0 < ·) : Finset ℕ+), ∑ w ∈ W, F u v w) hU
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      exact sum_subtype_of_mem (fun v : ℕ ↦ ∑ w ∈ W, F u v w) hV


theorem sharedShort_nat_grid_extend {E : Type*} [AddCommMonoid E]
    (U V U' V' : Finset ℕ) (W : Finset ℤ) (F : ℕ → ℕ → ℤ → E)
    (hU : U ⊆ U') (hV : V ⊆ V')
    (hF : ∀ u ∈ U', ∀ v ∈ V', ∀ w ∈ W, F u v w ≠ 0 → u ∈ U ∧ v ∈ V) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, F u v w) =
      ∑ u ∈ U', ∑ v ∈ V', ∑ w ∈ W, F u v w := by
  have he := sum_subset (product_subset_product hU (product_subset_product hV (Subset.refl W)))
    (f := fun p : ℕ × (ℕ × ℤ) ↦ F p.1 p.2.1 p.2.2) (by
      intro p hp hnot
      by_contra hne
      obtain ⟨hu, hrest⟩ := mem_product.mp hp
      obtain ⟨hv, hw⟩ := mem_product.mp hrest
      obtain ⟨hu', hv'⟩ := hF _ hu _ hv _ hw hne
      exact hnot (mem_product.mpr ⟨hu', mem_product.mpr ⟨hv', hw⟩⟩))
  simpa only [sum_product] using he

end
end Erdos287.PairPrimeMoment
