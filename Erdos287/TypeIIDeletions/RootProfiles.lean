import Erdos287.TypeIIDeletions.RootCount

namespace Erdos287.TypeIIDeletions

open scoped Classical

noncomputable def affineRootProfile {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (s e : ℕ) [NeZero (s * e)] [NeZero e] (a : ℤ) : Finset (ZMod (s * e)) :=
  Finset.univ.filter fun c => IsUnit c ∧ (c.val : ZMod s) = (a : ZMod s) ∧
    (c.val : ZMod e) ∈ unitAffineRoots J A B e

noncomputable def quotientRootProfile (s e : ℕ) [NeZero (s * e)] (a : ℤ) : Finset (ZMod (s * e)) :=
  Finset.univ.filter fun c => IsUnit c ∧ (c.val : ZMod s) = (a : ZMod s) ∧
    (c.val : ZMod e) = (a : ZMod e)

theorem fixed_residue_projection_injective (s e : ℕ) [NeZero (s * e)] (hse : s.Coprime e) (a : ℤ) :
    Set.InjOn (fun c : ZMod (s * e) => (c.val : ZMod e))
      {c : ZMod (s * e) | (c.val : ZMod s) = (a : ZMod s)} := by
  intro c hc d hd heq
  have hsmod := (ZMod.natCast_eq_natCast_iff c.val d.val s).mp (hc.trans hd.symm)
  have hemod := (ZMod.natCast_eq_natCast_iff c.val d.val e).mp heq
  have hmod : c.val ≡ d.val [MOD s * e] := by simpa only [hse.lcm_eq_mul] using Nat.mod_lcm hsmod hemod
  have hh := (ZMod.natCast_eq_natCast_iff c.val d.val (s * e)).mpr hmod
  simpa only [ZMod.natCast_zmod_val] using hh

theorem affineRootProfile_card {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (s e : ℕ) [NeZero (s * e)] [NeZero e] (hse : s.Coprime e) (a : ℤ) :
    (affineRootProfile J A B s e a).card ≤ (unitAffineRoots J A B e).card := by
  apply Finset.card_le_card_of_injOn (fun c : ZMod (s * e) => (c.val : ZMod e))
  · intro c hc
    exact (Finset.mem_filter.mp hc).2.2.2
  · intro c hc d hd heq
    exact fixed_residue_projection_injective s e hse a
      (Finset.mem_filter.mp hc).2.2.1 (Finset.mem_filter.mp hd).2.2.1 heq

theorem quotientRootProfile_card (s e : ℕ) [NeZero (s * e)] (hse : s.Coprime e) (a : ℤ) :
    (quotientRootProfile s e a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro c hc d hd
  have hc' := (Finset.mem_filter.mp hc).2
  have hd' := (Finset.mem_filter.mp hd).2
  exact fixed_residue_projection_injective s e hse a hc'.2.1 hd'.2.1 (hc'.2.2.trans hd'.2.2.symm)

theorem affineRootProfile_squarefree_card {ι : Type*} (J : Finset ι) (A : ι → ℕ) (B : ι → ℤ)
    (s e : ℕ) [NeZero (s * e)] [NeZero e] (hse : s.Coprime e) (a : ℤ)
    (he : Squarefree e) (hA : ∀ j ∈ J, (A j).Coprime e) :
    (affineRootProfile J A B s e a).card ≤ J.card ^ omega e :=
  (affineRootProfile_card J A B s e hse a).trans (unitAffineRoots_squarefree_card J A B e he hA)

end Erdos287.TypeIIDeletions
