import Erdos287.ClassicalDI.SharedShort.Deletion.GcdAboveDecay
import Erdos287.ClassicalDI.SharedShort.Deletion.CoefficientBudgets
import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.GcdAboveCoefficients

namespace Erdos287.ClassicalDI.SharedShort.Deletion
noncomputable section
open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients AffineDivisorMean Generic
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
theorem typeIIShared_gcdAbove_label_coefficients {ι : Type*} (R : Generic.Region ι) (J : ℕ)
    (c : Generic.Index → (LabelRole → ℕ) → ℂ)
    (hc : ∀ z ∈ R.domain, ∀ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖c z d‖ ≤ ∏ role, ((d role).divisors.card : ℝ) ^ J)
    (hbudget : 2 * (R.exponent + J + 1) ≤ sieveDimension) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.gcdAbove w, ∑ d ∈ squarefreeLabelTuples (R.labelValue z),
      ‖c z d‖ * R.indexWeight z) ≤
      R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  let R' : Generic.Region ι := { R with exponent := R.exponent + J + 1, exponent_bound := hbudget }
  calc
    _ ≤ ∑ z ∈ R.gcdAbove w, R'.indexWeight z := by
      apply sum_le_sum
      intro z hz
      exact label_coefficient_weight R (mem_filter.mp hz).1 J (c z) (hc z (mem_filter.mp hz).1)
    _ ≤ _ := R'.gcdAbove_weight_bound hw


end
end Erdos287.ClassicalDI.SharedShort.Deletion
