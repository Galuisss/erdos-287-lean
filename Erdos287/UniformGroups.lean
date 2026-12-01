import Erdos287.PrimeMoments

/-! Consecutive groups of equal size in the ordered template. -/

namespace Erdos287

/-- The group number in a template with 26 successive blocks of length `L`. -/
def consecutiveGroups (L : ℕ) (i : Fin (26 * L)) : Fin 26 := i.divNat

theorem consecutiveGroups_monotone (L : ℕ) : Monotone (consecutiveGroups L) := by
  intro i j hij
  change i.val / L ≤ j.val / L
  exact Nat.div_le_div_right hij

theorem groupFiber_consecutiveGroups_card (L : ℕ) (g : Fin 26) :
    (IntegerTemplate.groupFiber (consecutiveGroups L) g).card = L := by
  classical
  have hproj (j : Fin L) : consecutiveGroups L (finProdFinEquiv (g, j)) = g := by
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (g, j))
  have hcard : (Finset.univ : Finset (Fin L)).card =
      (IntegerTemplate.groupFiber (consecutiveGroups L) g).card := by
    apply Finset.card_bij (fun j _ => finProdFinEquiv (g, j))
    · intro j _
      simp only [IntegerTemplate.groupFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hproj j
    · intro i _ j _ hij
      exact (Prod.mk.inj (finProdFinEquiv.injective hij)).2
    · intro i hi
      have hg : consecutiveGroups L i = g := (Finset.mem_filter.mp hi).2
      refine ⟨i.modNat, Finset.mem_univ _, ?_⟩
      have h := finProdFinEquiv.apply_symm_apply i
      rw [← hg]
      exact h
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard.symm

end Erdos287
