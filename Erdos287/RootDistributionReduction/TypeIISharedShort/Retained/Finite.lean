import Erdos287.RootDistributionReduction.TypeIISharedShort.Retained.Stage
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteReindex

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

theorem typeIIShared_sum_five_first_last {α β γ δ ε ζ : Type*} [AddCommMonoid ζ]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ) (E : Finset ε)
    (f : α → β → γ → δ → ε → ζ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, f a b c d e) =
      ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ a ∈ A, f a b c d e := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  exact sum_comm

theorem typeIISharedTTRegion_point_sum (stage : SharedTTRegion) (mask : Prop) (z : ℂ) :
    (∑ r : SharedTTRegion, if mask ∧ stage = r then z else 0) = if mask then z else 0 := by
  by_cases h : mask <;> simp [h]

theorem typeIISharedTTRegion_sum_split (F : SharedTTRegion → ℂ) :
    (∑ r, F r) = F .retained + ∑ r ∈ (univ : Finset SharedTTRegion).erase .retained, F r := by
  have h := sum_erase_add (univ : Finset SharedTTRegion) F (mem_univ .retained)
  exact h.symm.trans (add_comm _ _)

end
end Erdos287.PairPrimeMoment
