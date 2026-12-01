import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace Erdos287.PairPrimeMoment
noncomputable section
open Finset
open scoped Classical

theorem sharedShort_pnat_image_sum {E : Type*} [AddCommMonoid E] (C : Finset ℕ+) (F : ℕ → E) :
    (∑ c ∈ C.image (fun c : ℕ+ ↦ (c : ℕ)), F c) = ∑ c ∈ C, F c := by
  exact sum_image (fun a ha b hb h ↦ Subtype.ext h)

end
end Erdos287.PairPrimeMoment
