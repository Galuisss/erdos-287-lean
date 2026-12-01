import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos287.PairPrimeMoment

open Finset
open scoped Classical

theorem finiteSubtype_sum_dite {ι γ : Type*} [Fintype ι] [AddCommMonoid γ]
    (p : ι → Prop) (F : {i // p i} → γ) :
    (∑ i : {i // p i}, F i) = ∑ i, if h : p i then F ⟨i, h⟩ else 0 := by
  calc
    _ = ∑ i ∈ univ.filter p, if h : p i then F ⟨i, h⟩ else 0 := by
      apply sum_bij (fun i hi ↦ i.val)
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, i.property⟩
      · intro i hi j hj he
        exact Subtype.ext he
      · intro i hi
        exact ⟨⟨i, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
      · intro i hi
        simp only [dif_pos i.property]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases hp : p i
      · simp only [ite_eq_left hp, dif_pos hp]
      · simp only [ite_eq_right hp, dif_neg hp]

end Erdos287.PairPrimeMoment
