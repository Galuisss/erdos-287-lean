import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Columns

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
noncomputable section
open Finset AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
noncomputable def Region.shortQuotientGcdPairTail {ι : Type*} (R : Region ι) (w : ℝ) : Finset Index :=
  R.shortQuotientGcdAboveAt false w ∪ R.shortQuotientGcdAboveAt true w

theorem Region.shortQuotientGcdPairTail_weight_bound {ι : Type*} (R : Region ι) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.shortQuotientGcdPairTail w, R.indexWeight z) ≤
      8 * R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  have h₁ := R.shortQuotientGcdAboveAt_weight_bound false hw
  have h₂ := R.shortQuotientGcdAboveAt_weight_bound true hw
  have he := Finset.sum_union_inter (s₁ := R.shortQuotientGcdAboveAt false w)
    (s₂ := R.shortQuotientGcdAboveAt true w) (f := R.indexWeight)
  have hn : 0 ≤ ∑ z ∈ R.shortQuotientGcdAboveAt false w ∩ R.shortQuotientGcdAboveAt true w,
      R.indexWeight z := Finset.sum_nonneg (fun z _ => R.weight_nonneg _ _ _ _)
  change (∑ z ∈ R.shortQuotientGcdAboveAt false w ∪ R.shortQuotientGcdAboveAt true w, R.indexWeight z) ≤ _
  linarith only [h₁, h₂, he, hn]
end
end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
