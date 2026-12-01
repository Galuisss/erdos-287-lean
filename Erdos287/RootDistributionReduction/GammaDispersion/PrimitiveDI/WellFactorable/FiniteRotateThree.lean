import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

theorem sharedShort_rotate_three_sums {ι κ ν E : Type*} [AddCommMonoid E]
    (Ps : Finset ι) (Ms : Finset κ) (Ts : Finset ν) (F : ι → κ → ν → E) :
    (∑ p ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, F p m t) = ∑ t ∈ Ts, ∑ p ∈ Ps, ∑ m ∈ Ms, F p m t := by
  simpa only [sum_product] using (sum_comm (s := Ps ×ˢ Ms) (t := Ts) (f := fun p t ↦ F p.1 p.2 t))

end
end Erdos287.PairPrimeMoment
