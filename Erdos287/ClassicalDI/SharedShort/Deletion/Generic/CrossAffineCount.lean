import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.CrossAffineArithmetic

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical
open Erdos287.AffineDivisorMean

noncomputable def Region.crossAffine {ι : Type*} (R : Region ι) (j : ι) (p : ℕ) : Finset Index :=
  R.domain.filter fun z => p ∣ z.2.2.1 ∧ p ∣ R.factorValue z true (Sum.inr j)

theorem Region.crossAffine_card {ι : Type*} (R : Region ι) (j : ι) (p : ℕ) (hp : p.Prime)
    (hA : ¬p ∣ R.slope j) (hB : ¬(p : ℤ) ∣ R.intercept j)
    (hgeom : 64 * R.S * R.V ≤ R.M) :
    ((R.crossAffine j p).card : ℝ) ≤ 10000 * R.volume / (p : ℝ) ^ 2 := by
  apply R.cross_class_card _ (Finset.filter_subset _ _) p hp
    (fun z hz => (Finset.mem_filter.mp hz).2.1) _ hgeom
  intro z hz z' hz' hs hn₁ hn₂
  have hzD := (Finset.mem_filter.mp hz).1
  have hz'D := (Finset.mem_filter.mp hz').1
  have hm := R.column_mem hzD false
  have hm' := R.column_mem hz'D false
  have : NeZero z.2.1 := ⟨(R.moduli_pos hm.2.1).ne'⟩
  have hu := (Finset.mem_filter.mp hm.2.2).2
  have hv := (Finset.mem_filter.mp hm'.2.2).2
  simp only [Index.column, Bool.false_eq_true, ite_false] at hu hv
  have huP := (Finset.mem_filter.mp hz).2.2
  have hvP := (Finset.mem_filter.mp hz').2.2
  simp only [Region.factorValue, dispersionValue, Sum.elim_inr, Index.column, ite_true] at huP hvP
  rw [← hs, ← hn₁] at hv
  rw [← hn₂] at hvP
  exact cross_affine_u_modEq _ _ _ _ _ _ _ _ _ hp (Finset.mem_filter.mp hm.2.1).2
    (Finset.mem_filter.mp hz).2.1 hA hB hu hv huP hvP

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
