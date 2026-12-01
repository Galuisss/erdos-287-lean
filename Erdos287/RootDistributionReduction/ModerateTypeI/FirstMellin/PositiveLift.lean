module

public import Mathlib.Data.PNat.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

 def positiveNatLift (C : Finset ℕ) (hC : ∀ c ∈ C, 0 < c) : Finset ℕ+ :=
  C.attach.image (fun c ↦ ⟨c.val, hC c.val c.property⟩)

 theorem mem_positiveNatLift (C : Finset ℕ) (hC : ∀ c ∈ C, 0 < c) (c : ℕ+) :
    c ∈ positiveNatLift C hC ↔ (c : ℕ) ∈ C := by
  classical
  constructor
  · intro hc
    obtain ⟨c', hc', he⟩ := mem_image.mp hc
    have hv : c'.val = (c : ℕ) := congrArg PNat.val he
    exact hv ▸ c'.property
  · intro hc
    exact mem_image.mpr ⟨⟨c, hc⟩, mem_attach C ⟨c, hc⟩, rfl⟩

 theorem positiveNatLift_sum {α : Type*} [AddCommMonoid α] (C : Finset ℕ)
    (hC : ∀ c ∈ C, 0 < c) (f : ℕ → α) :
    (∑ c ∈ positiveNatLift C hC, f c) = ∑ c ∈ C, f c := by
  classical
  apply sum_bij (fun (c : ℕ+) (_ : c ∈ positiveNatLift C hC) ↦ (c : ℕ))
  · intro c hc
    exact (mem_positiveNatLift C hC c).mp hc
  · intro c hc c' hc' he
    exact Subtype.ext he
  · intro c hc
    exact ⟨⟨c, hC c hc⟩, (mem_positiveNatLift C hC ⟨c, hC c hc⟩).mpr hc, rfl⟩
  · intro c hc
    rfl

end

end Erdos287.PairPrimeMoment
