import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.ColumnSwap
import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.AffineQuotientCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

theorem Region.quotientAffineOverlap_card {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (hesq : Squarefree e) (hA : ∀ j ∈ R.factors, (R.slope j).Coprime e)
    (hB : ∀ j ∈ R.factors, (R.intercept j).natAbs.Coprime e)
    (hroot : ∀ j ∈ R.factors, (((R.slope j : ℤ) * R.root + R.intercept j).natAbs).Coprime e)
    (hgeom : ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.labelOverlap (false, true) (true, false) e).card : ℝ) ≤
      ((R.factors.card : ℝ) ^ omega e) * (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) := by
  have hc : (R.labelOverlap (false, true) (true, false) e).card ≤
      (R.swapColumns.affineQuotientOverlap e).card := by
    apply Finset.card_le_card_of_injOn Index.swapColumns
    · intro z hz
      have hd := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(R.swapColumns_domain z).mpr hd.1,
        by simpa only [R.swapColumns_labelValue, Bool.not_false] using hd.2.2,
        by simpa only [R.swapColumns_labelValue, Bool.not_true] using hd.2.1⟩
    · intro a ha b hb heq
      have hh := congrArg Index.swapColumns heq
      simpa only [Index.swapColumns_involutive] using hh
  exact (by exact_mod_cast hc : ((R.labelOverlap (false, true) (true, false) e).card : ℝ) ≤
    (R.swapColumns.affineQuotientOverlap e).card).trans
    (R.swapColumns.affineQuotientOverlap_card e he hesq hA hB hroot hgeom)

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
