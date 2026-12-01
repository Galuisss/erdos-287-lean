import Erdos287.ClassicalDI.SharedShort.Mobius.Transport.FinitePartition

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Transport
noncomputable section
open Finset
open scoped Classical

theorem finite_gate_sum {ι E : Type*} [AddCommMonoid E] (S : Finset ι) (p : Prop) [Decidable p] (F : ι → E) :
    (if p then ∑ i ∈ S, F i else 0) = ∑ i ∈ S, if p then F i else 0 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false, sum_const_zero]

/-- Reindex a finite carrier using its actual membership witnesses. -/
theorem finite_sum_to_subtype {ι E : Type*} [AddCommMonoid E]
    (S : Finset ι) [Fintype ↥S] (F : ι → E) (G : ↥S → E)
    (hG : ∀ i (hi : i ∈ S), F i = G ⟨i, hi⟩) :
    (∑ i ∈ S, F i) = ∑ i : ↥S, G i := by
  apply sum_bij (fun i hi => ⟨i, hi⟩)
  · intro i hi
    exact mem_univ _
  · intro i hi j hj he
    exact congrArg Subtype.val he
  · intro i hi
    exact ⟨i.val, i.property, rfl⟩
  · exact hG

/-- Finite full-root indices commute with the genuine dependent divisor nodes. -/
theorem finite_pair_dependent_swap {ι κ μ ν E : Type*} [AddCommMonoid E]
    (I : Finset ι) (J : Finset κ) (D : Finset μ) (K : μ → Finset ν) (F : ι → κ → μ → ν → E) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ d ∈ D, ∑ k ∈ K d, F i j d k) =
      ∑ d ∈ D, ∑ k ∈ K d, ∑ i ∈ I, ∑ j ∈ J, F i j d k := by
  calc
    _ = ∑ i ∈ I, ∑ d ∈ D, ∑ j ∈ J, ∑ k ∈ K d, F i j d k := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = ∑ d ∈ D, ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K d, F i j d k := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      calc
        _ = ∑ i ∈ I, ∑ k ∈ K d, ∑ j ∈ J, F i j d k := by
          apply sum_congr rfl
          intro i hi
          rw [sum_comm]
        _ = _ := sum_comm

theorem finite_pair_gate_dependent_swap {ι κ μ ν E : Type*} [AddCommMonoid E]
    (I : Finset ι) (J : Finset κ) (D : Finset μ) (K : μ → Finset ν)
    (p : ι → κ → Prop) [∀ i j, Decidable (p i j)] (F : ι → κ → μ → ν → E) :
    (∑ i ∈ I, ∑ j ∈ J, if p i j then ∑ d ∈ D, ∑ k ∈ K d, F i j d k else 0) =
      ∑ d ∈ D, ∑ k ∈ K d, ∑ i ∈ I, ∑ j ∈ J, if p i j then F i j d k else 0 := by
  simp_rw [finite_gate_sum]
  exact finite_pair_dependent_swap I J D K _

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Transport
