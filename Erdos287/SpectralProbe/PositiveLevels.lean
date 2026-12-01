module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

def succPositiveLevel : ℕ ↪ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  inj' := by
    intro a b h
    have hh := congrArg (fun n : ℕ+ ↦ (n : ℕ)) h
    change a + 1 = b + 1 at hh
    omega

def positiveLevelRange (B : ℕ) : Finset ℕ+ := (Finset.range B).map succPositiveLevel

theorem mem_positiveLevelRange (B : ℕ) (l : ℕ+) :
    l ∈ positiveLevelRange B ↔ (l : ℕ) ≤ B := by
  classical
  constructor
  · intro hl
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hl
    have hh := congrArg (fun n : ℕ+ ↦ (n : ℕ)) he
    change i + 1 = (l : ℕ) at hh
    have hi' := Finset.mem_range.mp hi
    omega
  · intro hl
    apply Finset.mem_map.mpr
    refine ⟨(l : ℕ) - 1, Finset.mem_range.mpr ?_, ?_⟩
    · have hp := l.pos
      omega
    · apply Subtype.ext
      change (l : ℕ) - 1 + 1 = (l : ℕ)
      have hp := l.pos
      omega

theorem positiveLevelRange_card (B : ℕ) : (positiveLevelRange B).card = B := by
  simp only [positiveLevelRange, Finset.card_map, Finset.card_range]

theorem mem_positiveLevelRange_floor (B : ℝ) (l : ℕ+) :
    l ∈ positiveLevelRange ⌊B⌋₊ ↔ (l : ℝ) ≤ B := by
  rw [mem_positiveLevelRange, Nat.le_floor_iff' l.pos.ne']

theorem sum_eq_sum_of_nonzero_support {α β : Type*} [AddCommMonoid β]
    (I J : Finset α) (f : α → β)
    (hIJ : ∀ i ∈ I, f i ≠ 0 → i ∈ J) (hJI : ∀ i ∈ J, f i ≠ 0 → i ∈ I) :
    ∑ i ∈ I, f i = ∑ i ∈ J, f i := by
  classical
  have hI : (∑ i ∈ I, f i) = ∑ i ∈ I ∪ J, f i := by
    apply Finset.sum_subset Finset.subset_union_left
    intro i hi hnot
    by_contra hfi
    exact hnot (hJI i ((Finset.mem_union.mp hi).resolve_left hnot) hfi)
  have hJ : (∑ i ∈ J, f i) = ∑ i ∈ I ∪ J, f i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i hi hnot
    by_contra hfi
    exact hnot (hIJ i ((Finset.mem_union.mp hi).resolve_right hnot) hfi)
  exact hI.trans hJ.symm

end
end Erdos287.SpectralProbe
