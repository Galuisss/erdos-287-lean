import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.LabelOverlap

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

def Index.swapColumns (z : Index) : Index := ⟨z.1, z.2.1, z.2.2.2, z.2.2.1⟩

@[simp] theorem Index.swapColumns_involutive (z : Index) : z.swapColumns.swapColumns = z := rfl

noncomputable def Region.swapColumns {ι : Type*} (R : Region ι) : Region ι :=
  { R with
    lowerN := fun b => R.lowerN (!b)
    lengthN := fun b => R.lengthN (!b)
    n_start := fun b => R.n_start (!b)
    n_end_lower := fun b => R.n_end_lower (!b)
    n_end_upper := fun b => R.n_end_upper (!b)
    nonzero := fun b => R.nonzero (!b)
    values := fun b => R.values (!b) }

theorem Region.swapColumns_domain {ι : Type*} (R : Region ι) (z : Index) :
    z.swapColumns ∈ R.swapColumns.domain ↔ z ∈ R.domain := by
  simp only [Region.domain, Finset.mem_sigma, Region.swapColumns, Index.swapColumns,
    Bool.not_false, Bool.not_true, Region.progression, Region.moduli]
  tauto

theorem Region.swapColumns_labelValue {ι : Type*} (R : Region ι) (z : Index) (b t : Bool) :
    R.swapColumns.labelValue z.swapColumns (b, t) = R.labelValue z (!b, t) := by
  cases b <;> simp only [Region.labelValue, Region.factorValue, Region.swapColumns,
    Index.swapColumns, Index.column, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
