import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualLcmEnergy
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedNativeDictionary
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.ClassicalDI.SharedShort.Native.LabelClasses
import Erdos287.ClassicalDI.SharedShort.Native.LabelFrozenSource
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.ClassicalDI.SharedShort.Native.LabelSource
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.LabelDivision
import Erdos287.ClassicalDI.SharedShort.Native.FrozenPhysical
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelDivision
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPhysical

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus actualSharedLabelSquaredSource
  PairPrimeMoment.sharedShortFrozenPhysicalSource

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_class_extend
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hcl : ∀ p ∈ P, actualSharedLabelClass p.1 p.2 = cl) {G : ℝ}
    (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ G)
    (A₁ A₂ R₁ R₂ : Finset ℕ) (hA₁ : ∀ q ∈ A₁, 0 < q) (hA₂ : ∀ q ∈ A₂, 0 < q)
    (hmap : ∀ p ∈ P, actualSharedDividedLabelPair cl.mainLeft cl.mainRight p ∈ (A₁ ×ˢ A₂) ×ˢ (R₁ ×ˢ R₂))
    (Ms : Finset ℕ+) (Ns Hs : Finset ℕ) (dL dR t ℓ : ℕ+)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (∑ p ∈ P, ∑ m ∈ Ms,
      (actualSharedLabelSquaredSource Ns Hs p.1 p.2 dL dR m t ℓ
        (β p.1.val.1 p.2.val.1 t) τ x y scale).re) ≤
      ∑ q₁ ∈ A₁, ∑ q₂ ∈ A₂, ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, ∑ m ∈ Ms,
        PairPrimeMoment.sharedShortFrozenPhysicalSource
          (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
          cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y scale := by
  let Δ := A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap
  have hΔ : 0 < Δ := Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (Dispersion.zeroModeFixedModulus_pos A _)) hg
  let F (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := ∑ m ∈ Ms,
    PairPrimeMoment.sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ p.1.1 p.1.2 p.2.1 p.2.2 β τ x y scale
  have hb₁ : ∀ p ∈ P, cl.mainLeft ∣ p.1.val.2 := by
    intro p hp
    have he := congrArg SharedShortLabelClass.mainLeft (hcl p hp)
    change Nat.gcd (actualSharedLabelOverlap p.1 p.2) p.1.val.2 = cl.mainLeft at he
    exact he ▸ Nat.gcd_dvd_right _ _
  have hb₂ : ∀ p ∈ P, cl.mainRight ∣ p.2.val.2 := by
    intro p hp
    have he := congrArg SharedShortLabelClass.mainRight (hcl p hp)
    change Nat.gcd (actualSharedLabelOverlap p.1 p.2) p.2.val.2 = cl.mainRight at he
    exact he ▸ Nat.gcd_dvd_right _ _
  calc
    _ = ∑ p ∈ P, F (actualSharedDividedLabelPair cl.mainLeft cl.mainRight p) := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro m hm
      exact actualSharedLabelSquaredSource_frozen_physical Ns Hs p.1 p.2 cl (hcl p hp) (hG p hp)
        dL dR m t ℓ β τ x y scale
    _ ≤ _ := actualSharedDividedLabelPair_sum_le P cl.mainLeft cl.mainRight A₁ A₂ R₁ R₂ hb₁ hb₂ hmap F (by
      intro p hp
      obtain ⟨hq, hr⟩ := mem_product.mp hp
      obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
      apply sum_nonneg
      intro m hm
      exact PairPrimeMoment.sharedShortFrozenPhysicalSource_nonneg Δ cl G Ns Hs dL dR m t ℓ p.1.1 p.1.2 p.2.1 p.2.2
        hΔ ha₁ ha₂ dL.pos dR.pos t.pos ℓ.pos (hA₁ _ hq₁) (hA₂ _ hq₂) β τ x y scale)

end
end Erdos287.ClassicalDI.SharedShort.Native
