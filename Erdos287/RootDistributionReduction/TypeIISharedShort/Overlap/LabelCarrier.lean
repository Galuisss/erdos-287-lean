import Erdos287.RootDistributionReduction.TypeIISupport

namespace Erdos287.PairPrimeMoment

open Finset

theorem typeIIShared_pairLabelCarrier_sum {γ : Type*} [AddCommMonoid γ]
    (S T : Finset ℕ) (F : (TypeIIDeletions.LabelRole → ℕ) → γ) :
    (∑ d ∈ pairLabelCarrier S T, F d) =
      ∑ p ∈ S ×ˢ T, ∑ q ∈ S ×ˢ T, F (twoColumnLabels p.1 p.2 q.1 q.2) := by
  classical
  rw [pairLabelCarrier, sum_image twoColumnLabels_injective.injOn, sum_product]

end Erdos287.PairPrimeMoment
