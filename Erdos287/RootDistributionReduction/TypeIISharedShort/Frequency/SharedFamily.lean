import Erdos287.RootDistributionReduction.TypeIISharedShort.Frequency.FamilyTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_sum_family_tail_bound {α : Type*} (I : Finset α) (J : Finset ℤ)
    (f : α → ℤ → ℂ) (E : α → ℝ)
    (hb : ∀ i ∈ I, ‖(∑' h : ℤ, f i h) - ∑ h ∈ J, f i h‖ ≤ E i) :
    ‖(∑ i ∈ I, ∑' h : ℤ, f i h) - ∑ h ∈ J, ∑ i ∈ I, f i h‖ ≤ ∑ i ∈ I, E i := by
  rw [sum_comm, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum hb)

end
end Erdos287.PairPrimeMoment
