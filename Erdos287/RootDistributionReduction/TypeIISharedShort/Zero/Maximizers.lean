module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace Erdos287.PairPrimeMoment

theorem typeIIShared_finite_maximizers_on {ι α : Type*} [ConditionallyCompleteLinearOrder α] (T : Finset ι)
    (κ : ι → Type*) [∀ i, Nonempty (κ i)] (hκ : ∀ i ∈ T, Finite (κ i))
    (F : ∀ i, κ i → α) :
    ∃ c : ∀ i, κ i, ∀ i ∈ T, F i (c i) = ⨆ x : κ i, F i x := by
  classical
  have hh (i : ι) : ∃ c : κ i, i ∈ T → F i c = ⨆ x : κ i, F i x := by
    by_cases hi : i ∈ T
    · letI : Finite (κ i) := hκ i hi
      obtain ⟨c, hc⟩ := (exists_eq_ciSup_of_finite (f := F i))
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty (κ i)), fun h => (hi h).elim⟩
  choose c hc using hh
  exact ⟨c, hc⟩

end Erdos287.PairPrimeMoment
