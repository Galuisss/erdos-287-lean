import Erdos287.ClassicalDI.SharedShort.Mobius.Remainder.Decay

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic
noncomputable section
open Finset AffineDivisorMean
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
noncomputable def Region.shortQuotientGcdAboveAt {ι : Type*} (R : Region ι) (b : Bool)
    (w : ℝ) : Finset Index :=
  R.domain.filter fun z => w < (Nat.gcd z.2.1 (R.labelValue z (b, true)) : ℝ)

theorem Region.swapColumns_shortQuotientGcdAbove {ι : Type*} (R : Region ι) (w : ℝ) (z : Index) :
    z.swapColumns ∈ R.swapColumns.shortQuotientGcdAbove w ↔ z ∈ R.shortQuotientGcdAboveAt true w := by
  simp only [Region.shortQuotientGcdAbove, Region.shortQuotientGcdAboveAt, Finset.mem_filter]
  rw [R.swapColumns_domain z, R.swapColumns_labelValue z false true]
  rfl

theorem Region.shortQuotientGcdAboveAt_sum {ι : Type*} (R : Region ι) (w : ℝ) :
    (∑ z ∈ R.shortQuotientGcdAboveAt true w, R.indexWeight z) =
      ∑ z ∈ R.swapColumns.shortQuotientGcdAbove w, R.swapColumns.indexWeight z := by
  apply Finset.sum_bij (fun z _ => z.swapColumns)
  · intro z hz
    exact (R.swapColumns_shortQuotientGcdAbove w z).mpr hz
  · intro z hz z' hz' he
    simpa only [Index.swapColumns_involutive] using congrArg Index.swapColumns he
  · intro z hz
    refine ⟨z.swapColumns, ?_, z.swapColumns_involutive⟩
    exact (R.swapColumns_shortQuotientGcdAbove w z.swapColumns).mp
      (by simpa only [Index.swapColumns_involutive] using hz)
  · intro z hz
    exact (R.swapColumns_indexWeight z).symm

theorem Region.shortQuotientGcdAboveAt_weight_bound {ι : Type*} (R : Region ι) (b : Bool) {w : ℝ}
    (hw : Real.exp ((Real.log R.x) ^ (1 / 4 : ℝ)) ≤ w) :
    (∑ z ∈ R.shortQuotientGcdAboveAt b w, R.indexWeight z) ≤
      4 * R.volume * Real.exp (-((Real.log R.x) ^ (1 / 16 : ℝ)) / 8) := by
  cases b
  · exact R.shortQuotientGcdAbove_weight_bound hw
  · rw [R.shortQuotientGcdAboveAt_sum w]
    exact R.swapColumns.shortQuotientGcdAbove_weight_bound hw
end
end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
