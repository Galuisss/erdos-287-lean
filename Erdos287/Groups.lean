import Mathlib

namespace Erdos287

/-- A set in `[0,N]` avoiding the differences `[a,b]` has at most `a` elements
when `N < a+b`. Translate its minimum to zero and fold the upper end down by `b`. -/
theorem card_le_of_avoids_differences (s : Finset ℕ) (a b N : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hN : N < a + b)
    (hbound : ∀ x ∈ s, x ≤ N)
    (havoid : ∀ x ∈ s, ∀ y ∈ s, a ≤ y - x → y - x ≤ b → False) :
    s.card ≤ a := by
  classical
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm : m ∈ s := s.min'_mem hs
    have hmin : ∀ x ∈ s, m ≤ x := fun x hx => s.min'_le x hx
    let f : ℕ → ℕ := fun x => if x - m < a then x - m else x - m - b
    have hf : ∀ x ∈ s, f x < a := by
      intro x hx
      dsimp [f]
      split_ifs with h
      · exact h
      · have hxN := hbound x hx
        omega
    have hinj : Set.InjOn f (s : Set ℕ) := by
      intro x hx y hy heq
      have hmx := hmin x hx
      have hmy := hmin y hy
      have hxN := hbound x hx
      have hyN := hbound y hy
      have hdx : x - m < a ∨ b < x - m := by
        by_cases h : x - m < a
        · exact Or.inl h
        · exact Or.inr (by
            by_contra hn
            exact havoid m hm x hx (by omega) (by omega))
      have hdy : y - m < a ∨ b < y - m := by
        by_cases h : y - m < a
        · exact Or.inl h
        · exact Or.inr (by
            by_contra hn
            exact havoid m hm y hy (by omega) (by omega))
      dsimp [f] at heq
      split_ifs at heq with hxlo hylo
      · omega
      · have hdiff : y - x = b := by omega
        exact False.elim (havoid x hx y hy (by omega) (by omega))
      · have hdiff : x - y = b := by omega
        exact False.elim (havoid y hy x hx (by omega) (by omega))
      · omega
    calc
      s.card ≤ (Finset.range a).card :=
        Finset.card_le_card_of_injOn f (by simpa [Set.MapsTo] using hf) hinj
      _ = a := Finset.card_range a
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Eight of the 26 group centers contain a pair whose positive difference is in `[7,19]`. -/
theorem exists_good_group_pair (s : Finset (Fin 26)) (hs : 8 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, 7 ≤ j.val - i.val ∧ j.val - i.val ≤ 19 := by
  classical
  by_contra h
  have hcard : (s.image Fin.val).card ≤ 7 := by
    apply card_le_of_avoids_differences (s.image Fin.val) 7 19 25
    · norm_num
    · norm_num
    · norm_num
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.le_of_lt_succ i.isLt
    · intro x hx y hy hlo hhi
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact h ⟨i, hi, j, hj, hlo, hhi⟩
  have himage : (s.image Fin.val).card = s.card :=
    Finset.card_image_of_injective s Fin.val_injective
  omega

end Erdos287
