import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.PairCount

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeIISharedWeightedPairCount {ι : Type*} [Fintype ι]
    (q c : ι → ℕ) [∀ i, NeZero (q i)] (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ)
    (κ : ι → ι → ℂ) (Y : ℕ) : ℝ :=
  ∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V,
    (‖κ i z‖ * (‖C i‖ * ‖C z‖)) * (‖β m‖ * ‖β n‖) *
      (typeIISharedPairCount (q i) (q z) (c i) (c z) m n Y).card

end
end Erdos287.PairPrimeMoment
