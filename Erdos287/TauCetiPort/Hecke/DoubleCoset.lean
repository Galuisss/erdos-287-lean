/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti.NumberTheory.HeckeRing.Basic at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2 for Lean 4.35.
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open DoubleCoset
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The quotient indexing the right cosets of `H g K`. -/
abbrev RightIndex (H K : Subgroup G) (g : G) :=
  K ⧸ (ConjAct.toConjAct g⁻¹ • H).subgroupOf K

lemma conjugate_mem_of_mk_eq (H K : Subgroup G) (g : G) {u v : K}
    (h : (QuotientGroup.mk u : RightIndex H K g) = QuotientGroup.mk v) :
    g * ((u : G)⁻¹ * v) * g⁻¹ ∈ H := by
  have hm := QuotientGroup.eq.mp h
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def] at hm
  simpa [ConjAct.ofConjAct_toConjAct] using hm

noncomputable def rightRep (H K : Subgroup G) (g : G) (q : RightIndex H K g) : G :=
  g * (q.out : G)⁻¹

/-- Shimura's decomposition by right cosets, with no repetitions. -/
theorem doubleCoset_eq_iUnion (H K : Subgroup G) (g : G) :
    doubleCoset g H K =
      ⋃ q : RightIndex H K g, MulOpposite.op (rightRep H K g q) • (H : Set G) := by
  rw [← doubleCoset_union_rightCoset]
  refine le_antisymm (Set.iUnion_subset fun t ↦ ?_) (Set.iUnion_subset fun q ↦ ?_)
  · refine Set.subset_iUnion_of_subset (QuotientGroup.mk t⁻¹) (le_of_eq ?_)
    refine (rightCoset_eq_iff H).mpr ?_
    have h := conjugate_mem_of_mk_eq H K g (Quotient.out_eq (QuotientGroup.mk t⁻¹))
    simpa [rightRep, mul_assoc] using h
  · exact Set.subset_iUnion_of_subset ((q.out)⁻¹) (le_of_eq (by simp [rightRep]))

theorem rightRep_coset_injective (H K : Subgroup G) (g : G) :
    Function.Injective fun q : RightIndex H K g ↦
      MulOpposite.op (rightRep H K g q) • (H : Set G) := by
  intro q r hqr
  have h := (rightCoset_eq_iff H).mp hqr.symm
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def]
  simpa [rightRep, ConjAct.ofConjAct_toConjAct, mul_assoc] using h

lemma rightRep_mem (H K : Subgroup G) (g : G) (q : RightIndex H K g) :
    rightRep H K g q ∈ doubleCoset g H K := by
  exact mem_doubleCoset.mpr ⟨1, H.one_mem, (q.out : G)⁻¹,
    K.inv_mem q.out.property, by simp [rightRep]⟩

/-- Two complete, nonrepeating right-coset families have a compatible bijection. -/
theorem exists_bijective_coset_eq (H K : Subgroup G) (g : G)
    {ι : Type*} (a : ι → G)
    (hcover : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G)) :
    ∃ φ : ι → RightIndex H K g, Function.Bijective φ ∧
      ∀ i, MulOpposite.op (a i) • (H : Set G) =
        MulOpposite.op (rightRep H K g (φ i)) • (H : Set G) := by
  classical
  have hself (x : G) : x ∈ MulOpposite.op x • (H : Set G) :=
    mem_own_rightCoset H.toSubmonoid x
  have hex (x : G) (hx : x ∈ doubleCoset g H K) :
      ∃ q, MulOpposite.op x • (H : Set G) =
        MulOpposite.op (rightRep H K g q) • (H : Set G) := by
    rw [doubleCoset_eq_iUnion] at hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    exact ⟨q, (rightCoset_eq_iff H).mpr
      (by simpa using H.inv_mem ((mem_rightCoset_iff _).mp hq))⟩
  choose φ hφ using fun i ↦ hex (a i) (hcover ▸ Set.mem_iUnion_of_mem i (hself (a i)))
  have hφinj : Function.Injective φ := by
    intro i j hij
    apply hinj
    change MulOpposite.op (a i) • (H : Set G) = MulOpposite.op (a j) • (H : Set G)
    rw [hφ i, hφ j, hij]
  refine ⟨φ, ⟨hφinj, fun q ↦ ?_⟩, hφ⟩
  have hmem := rightRep_mem H K g q
  rw [hcover] at hmem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  have he : MulOpposite.op (rightRep H K g q) • (H : Set G) =
      MulOpposite.op (a i) • (H : Set G) :=
    (rightCoset_eq_iff H).mpr
      (by simpa using H.inv_mem ((mem_rightCoset_iff _).mp hi))
  exact ⟨i, (rightRep_coset_injective H K g (he.trans (hφ i))).symm⟩

lemma invariant_eq_of_coset_eq {A : Type*} (H : Subgroup G) (F : G → A)
    (hF : ∀ h ∈ H, ∀ x, F (h * x) = F x) {a b : G}
    (h : MulOpposite.op a • (H : Set G) = MulOpposite.op b • (H : Set G)) :
    F a = F b := by
  have hm : b * a⁻¹ ∈ H := (rightCoset_eq_iff H).mp h
  simpa using (hF (b * a⁻¹) hm a).symm

/-- Finite sums of invariant summands are independent of all right-coset choices. -/
theorem sum_eq_of_rightCosets {A : Type*} [AddCommMonoid A]
    (H K : Subgroup G) (g : G) [Fintype (RightIndex H K g)]
    {ι : Type*} [Fintype ι] (a : ι → G)
    (hcover : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G))
    (F : G → A) (hF : ∀ h ∈ H, ∀ x, F (h * x) = F x) :
    ∑ q, F (rightRep H K g q) = ∑ i, F (a i) := by
  obtain ⟨φ, hbij, hφ⟩ := exists_bijective_coset_eq H K g a hcover hinj
  exact (Fintype.sum_bijective φ hbij _ _ fun i ↦
    invariant_eq_of_coset_eq H F hF (hφ i)).symm

end Erdos287.TauCetiPort.Hecke
