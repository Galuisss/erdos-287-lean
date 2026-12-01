import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelArithmeticInequalities

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped Classical

structure SharedShortLabelClass where
  overlap : ℕ
  auxLeft : ℕ
  auxRight : ℕ
  mainLeft : ℕ
  mainRight : ℕ
  deriving DecidableEq

def sharedShortLabelClassCarrier (B : ℕ) : Finset SharedShortLabelClass :=
  ((Icc 1 B) ×ˢ ((Icc 1 B) ×ˢ ((Icc 1 B) ×ˢ ((Icc 1 B) ×ˢ (Icc 1 B))))).image
    (fun p : ℕ × (ℕ × (ℕ × (ℕ × ℕ))) ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)

theorem mem_sharedShortLabelClassCarrier (B : ℕ) (c : SharedShortLabelClass) :
    c ∈ sharedShortLabelClassCarrier B ↔ c.overlap ∈ Icc 1 B ∧ c.auxLeft ∈ Icc 1 B ∧
      c.auxRight ∈ Icc 1 B ∧ c.mainLeft ∈ Icc 1 B ∧ c.mainRight ∈ Icc 1 B := by
  constructor
  · intro hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    obtain ⟨hg, hp⟩ := mem_product.mp hp
    obtain ⟨ha, hp⟩ := mem_product.mp hp
    obtain ⟨hb, hp⟩ := mem_product.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hp
    exact ⟨hg, ha, hb, hr, hs⟩
  · rintro ⟨hg, ha, hb, hr, hs⟩
    exact mem_image.mpr ⟨(c.overlap, c.auxLeft, c.auxRight, c.mainLeft, c.mainRight),
      mem_product.mpr ⟨hg, mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, mem_product.mpr ⟨hr, hs⟩⟩⟩⟩,
      by cases c; rfl⟩

theorem sharedShortLabelClassCarrier_card (B : ℕ) : (sharedShortLabelClassCarrier B).card ≤ B ^ 5 := by
  apply card_image_le.trans_eq
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
  ring

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelClass (l z : ActualDensityLabel A e N Aux WF 1) : SharedShortLabelClass :=
  let g := actualSharedLabelOverlap l z
  ⟨g, Nat.gcd g l.val.1, Nat.gcd g z.val.1, Nat.gcd g l.val.2, Nat.gcd g z.val.2⟩

def actualSharedLabelClasses (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1)) :
    Finset SharedShortLabelClass := P.image (fun p ↦ actualSharedLabelClass p.1 p.2)

theorem actualSharedLabelClass_mem_carrier (l z : ActualDensityLabel A e N Aux WF 1) (B : ℕ)
    (hB : actualSharedLabelOverlap l z ≤ B) : actualSharedLabelClass l z ∈ sharedShortLabelClassCarrier B := by
  have hg := actualSharedLabelOverlap_pos l z
  have hbound (v : ℕ) (hv : 0 < v) : Nat.gcd (actualSharedLabelOverlap l z) v ∈ Icc 1 B :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hv, (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ v)).trans hB⟩
  exact (mem_sharedShortLabelClassCarrier B _).mpr
    ⟨mem_Icc.mpr ⟨hg, hB⟩, hbound _ (Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero),
      hbound _ (Nat.pos_of_ne_zero (actualDensityLabel_good z).1.ne_zero),
      hbound _ (Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1),
      hbound _ (Nat.pos_of_mul_pos_right (actualDensityLabel_good z).2.2.2.1)⟩

theorem actualSharedLabelClasses_card_le
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1)) (B : ℕ)
    (hB : ∀ p ∈ P, actualSharedLabelOverlap p.1 p.2 ≤ B) : (actualSharedLabelClasses P).card ≤ B ^ 5 := by
  apply (card_le_card ?_).trans (sharedShortLabelClassCarrier_card B)
  intro c hc
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
  exact actualSharedLabelClass_mem_carrier p.1 p.2 B (hB p hp)

theorem actualSharedLabelClasses_sum {E : Type*} [AddCommMonoid E]
    (P : Finset (ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1))
    (F : ActualDensityLabel A e N Aux WF 1 × ActualDensityLabel A e N Aux WF 1 → E) :
    (∑ p ∈ P, F p) = ∑ c ∈ actualSharedLabelClasses P,
      ∑ p ∈ P.filter (fun p ↦ actualSharedLabelClass p.1 p.2 = c), F p :=
  (sum_fiberwise_of_maps_to (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩) F).symm

end
end Erdos287.PairPrimeMoment
