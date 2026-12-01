import Erdos287.ClassicalDI.SharedShort.Deletion.Generic.FixedRootCount

namespace Erdos287.ClassicalDI.SharedShort.Deletion.Generic

open scoped Classical

noncomputable def mergedRoot (a : ℤ) (e : ℕ) (c : ZMod e) (s : ℕ) : ZMod (s * e) :=
  if h : s.Coprime e then (ZMod.chineseRemainder h).symm ((a : ZMod s), c) else 1

theorem mergedRoot_unit (a : ℤ) (e s : ℕ) (c : ZMod e)
    (ha : IsUnit (a : ZMod s)) (hc : IsUnit c) : IsUnit (mergedRoot a e c s) := by
  unfold mergedRoot
  split_ifs with h
  · exact (Prod.isUnit_iff.mpr ⟨ha, hc⟩).map (ZMod.chineseRemainder h).symm.toRingHom
  · exact isUnit_one

theorem mergedRoot_natCast (a : ℤ) (e s n : ℕ) (hse : s.Coprime e)
    (hn : (n : ZMod s) = (a : ZMod s)) :
    (n : ZMod (s * e)) = mergedRoot a e (n : ZMod e) s := by
  rw [mergedRoot, dite_eq_left hse]
  apply (ZMod.chineseRemainder hse).injective
  rw [map_natCast, RingEquiv.apply_symm_apply]
  exact Prod.ext hn rfl

noncomputable def Region.rootPairDomain {ι : Type*} (R : Region ι) (e : ℕ)
    (S₁ S₂ : Finset (ZMod e)) : Finset Index :=
  R.domain.filter fun z => z.2.1.Coprime e ∧
    ((z.1 * z.2.2.1 : ℕ) : ZMod e) ∈ S₁ ∧ ((z.1 * z.2.2.2 : ℕ) : ZMod e) ∈ S₂

theorem Region.rootPairDomain_card {ι : Type*} (R : Region ι) (e : ℕ) (he : 0 < e)
    (S₁ S₂ : Finset (ZMod e)) (hS₁ : ∀ c ∈ S₁, IsUnit c)
    (hgeom : ∀ s ∈ R.moduli, (s : ℝ) * e ≤ R.M) :
    ((R.rootPairDomain e S₁ S₂).card : ℝ) ≤ (S₁.card : ℝ) * S₂.card *
      (10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e)) := by
  let F := fun c : ZMod e × ZMod e => R.fixedRootDomain e
    (mergedRoot R.root e c.1) (mergedRoot R.root e c.2)
  have hs : R.rootPairDomain e S₁ S₂ ⊆ (S₁ ×ˢ S₂).biUnion F := by
    intro z hz
    have hd := Finset.mem_filter.mp hz
    have hm₁ := R.column_mem hd.1 false
    have hm₂ := R.column_mem hd.1 true
    have h₁ := (Finset.mem_filter.mp hm₁.2.2).2
    have h₂ := (Finset.mem_filter.mp hm₂.2.2).2
    simp only [Index.column, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂
    exact Finset.mem_biUnion.mpr ⟨⟨((z.1 * z.2.2.1 : ℕ) : ZMod e), ((z.1 * z.2.2.2 : ℕ) : ZMod e)⟩,
      Finset.mem_product.mpr ⟨hd.2.2.1, hd.2.2.2⟩, Finset.mem_filter.mpr ⟨hd.1,
        mergedRoot_natCast _ _ _ _ hd.2.1 h₁, mergedRoot_natCast _ _ _ _ hd.2.1 h₂⟩⟩
  calc
    _ ≤ (((S₁ ×ˢ S₂).biUnion F).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ ∑ c ∈ S₁ ×ˢ S₂, ((F c).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le :
      ((S₁ ×ˢ S₂).biUnion F).card ≤ ∑ c ∈ S₁ ×ˢ S₂, (F c).card)
    _ ≤ ∑ _c ∈ S₁ ×ˢ S₂, 10000 * (R.volume / (e : ℝ) ^ 2 + R.M * R.V / e) :=
      Finset.sum_le_sum (fun c hc => R.fixedRootDomain_card e he _ _
        (fun s hs => mergedRoot_unit _ _ _ _ (Finset.mem_filter.mp hs).2
          (hS₁ c.1 (Finset.mem_product.mp hc).1)) hgeom)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]

end Erdos287.ClassicalDI.SharedShort.Deletion.Generic
