/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti.NumberTheory.HeckeRing.Basic and
TauCeti.NumberTheory.ModularForms.HeckeSlash.Composition at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2, retaining only weight zero.
-/
module

public import Erdos287.TauCetiPort.Hecke.DoubleCoset
public import Mathlib.Algebra.Group.Action.Basic

@[expose] public section

namespace Erdos287.TauCetiPort.Hecke

open DoubleCoset
open scoped Pointwise

variable {G X A : Type*} [Group G] [MulAction G X] [AddCommMonoid A]

/-- The weight-zero sum of actual translates of a function. -/
def weightZeroSum {ι : Type*} [Fintype ι] (a : ι → G) (f : X → A) (x : X) : A :=
  ∑ i, f (a i • x)

theorem weightZeroSum_eq_of_rightCosets (H K : Subgroup G) (g : G)
    [Fintype (RightIndex H K g)]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → G) (b : κ → G)
    (ha : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hia : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G))
    (hb : doubleCoset g H K = ⋃ i, MulOpposite.op (b i) • (H : Set G))
    (hib : Function.Injective fun i ↦ MulOpposite.op (b i) • (H : Set G))
    (f : X → A) (hf : ∀ h ∈ H, ∀ x, f (h • x) = f x) :
    weightZeroSum a f = weightZeroSum b f := by
  funext x
  have hinv : ∀ h ∈ H, ∀ a : G, f ((h * a) • x) = f (a • x) := by
    intro h hh a
    simpa only [mul_smul] using hf h hh (a • x)
  exact (sum_eq_of_rightCosets H K g a ha hia (fun a => f (a • x)) hinv).symm.trans
    (sum_eq_of_rightCosets H K g b hb hib (fun a => f (a • x)) hinv)

/-- Composition uses actual products of representatives. -/
theorem weightZeroSum_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → G) (b : κ → G) (f : X → A) :
    weightZeroSum b (weightZeroSum a f) =
      weightZeroSum (fun p : ι × κ => a p.1 * b p.2) f := by
  funext x
  simp only [weightZeroSum, Fintype.sum_prod_type, mul_smul]
  exact Finset.sum_comm

/-- The products cover precisely the product of the two genuine double cosets. -/
theorem doubleCoset_mul_eq_iUnion {H K L : Subgroup G} {g h : G}
    {ι κ : Type*} (a : ι → G) (b : κ → G)
    (ha : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hb : doubleCoset h K L = ⋃ j, MulOpposite.op (b j) • (K : Set G)) :
    doubleCoset g H K * doubleCoset h K L =
      ⋃ p : ι × κ, MulOpposite.op (a p.1 * b p.2) • (H : Set G) := by
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hb ▸ hv)
    have hg : v * (b j)⁻¹ ∈ K := (mem_rightCoset_iff _).mp hj
    obtain ⟨h₁, hh₁, h₂, hh₂, hu'⟩ := mem_doubleCoset.mp hu
    have hug : u * (v * (b j)⁻¹) ∈ doubleCoset g H K :=
      mem_doubleCoset.mpr ⟨h₁, hh₁, h₂ * (v * (b j)⁻¹), K.mul_mem hh₂ hg,
        by rw [hu', mul_assoc]⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ha ▸ hug)
    exact Set.mem_iUnion.mpr ⟨(i, j), (mem_rightCoset_iff _).mpr
      (by simpa [mul_assoc] using (mem_rightCoset_iff _).mp hi)⟩
  · intro hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    have hxa : x * (b p.2)⁻¹ * (a p.1)⁻¹ ∈ H := by
      simpa [mul_assoc] using (mem_rightCoset_iff _).mp hp
    have hma : a p.1 ∈ doubleCoset g H K :=
      ha ▸ Set.mem_iUnion.mpr ⟨p.1, (mem_rightCoset_iff _).mpr (by simp)⟩
    have hmb : b p.2 ∈ doubleCoset h K L :=
      hb ▸ Set.mem_iUnion.mpr ⟨p.2, (mem_rightCoset_iff _).mpr (by simp)⟩
    obtain ⟨h₁, hh₁, h₂, hh₂, ha'⟩ := mem_doubleCoset.mp hma
    refine ⟨x * (b p.2)⁻¹, mem_doubleCoset.mpr
      ⟨x * (b p.2)⁻¹ * (a p.1)⁻¹ * h₁, H.mul_mem hxa hh₁, h₂, hh₂, ?_⟩,
      b p.2, hmb, by simp⟩
    rw [mul_assoc _ h₁ g, mul_assoc _ (h₁ * g) h₂, ← ha', inv_mul_cancel_right]

end Erdos287.TauCetiPort.Hecke
