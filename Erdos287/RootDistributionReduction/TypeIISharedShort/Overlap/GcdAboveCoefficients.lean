import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.GcdAboveDecay
import Erdos287.RootDistributionReduction.TypeIIDeletions

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset TypeIIDeletions

theorem typeIIShared_gcdAbove_label_coefficients {ι : Type*} (R : Region ι) (J : ℕ)
    (c : Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖c z d‖ ≤ ∏ role, ((d role).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.gcdAbove w, ∑ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let R' : Region ι := { R with exponent := R.exponent + J + 1, exponent_bound := hbudget }
  calc
    _ ≤ ∑ z ∈ R.gcdAbove w, R'.indexWeight z := by
      apply sum_le_sum
      intro z hz
      exact label_coefficient_weight R (mem_filter.mp hz).1 J (c z) (hc z (mem_filter.mp hz).1)
    _ ≤ _ := R'.gcdAbove_weight_bound hw

end
end Erdos287.PairPrimeMoment
