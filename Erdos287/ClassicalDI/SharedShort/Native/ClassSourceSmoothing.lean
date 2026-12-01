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
import Erdos287.ClassicalDI.SharedShort.Native.FrozenPhysical
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.ClassicalDI.SharedShort.Native.LabelClasses
import Erdos287.ClassicalDI.SharedShort.Native.LabelDivision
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelPositiveExtension
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelPositiveExtension
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPhysicalSmoothing

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus actualSharedLabelSquaredSource
  PairPrimeMoment.sharedShortFrozenPhysicalSource

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_class_smooth
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hcl : ∀ p ∈ P, actualSharedLabelClass p.1 p.2 = cl) {G : ℝ}
    (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ G)
    (Qs R₁ R₂ : Finset ℕ) (hQs : ∀ q ∈ Qs, 0 < q)
    (hlabel : ∀ p ∈ P, actualSharedDividedLabelPair cl.mainLeft cl.mainRight p ∈ (Qs ×ˢ Qs) ×ˢ (R₁ ×ˢ R₂))
    (Ms : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ) (dL dR t ℓ : ℕ+)
    {D C B : ℝ} (hD : 0 < D) (hC : 0 < C) (hB : 0 ≤ B) (Cs : Finset ℕ+)
    (hR₁ : ∀ r ∈ R₁, D ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D)
    (hCs : ∀ c ∈ Cs, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C)
    (hmap : ∀ r ∈ R₂, ∀ m ∈ Ms, r * m ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)))
    (hdiv : ∀ c ∈ Cs, (c.val.divisors.card : ℝ) ≤ B)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (hK : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂), p.1 * p.2 ∈ K)
    (hW : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
        a * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ p ∈ P, ∑ m ∈ Ms, (actualSharedLabelSquaredSource Ns Hs p.1 p.2 dL dR m t ℓ
      (β p.1.val.1 p.2.val.1 t) τ x y a).re) ≤
      B * (∑ q₂ ∈ Qs, ∑ q₁ ∈ Qs,
        (‖sharedShortFrozenSmoothedSource D C
          (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
          cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y a‖ +
        ‖sharedShortFrozenSmoothedSource D (2 * C)
          (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
          cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y a‖)) := by
  let Δ := A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap
  have hΔ : 0 < Δ := Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (Dispersion.zeroModeFixedModulus_pos A _)) hg
  let Mnat := Ms.image (fun m : ℕ+ ↦ (m : ℕ))
  have hmap' : ∀ r ∈ R₂, ∀ m ∈ Mnat, r * m ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)) := by
    intro r hr m hm
    obtain ⟨mm, hmm, heq⟩ := mem_image.mp hm
    rw [← heq]
    exact hmap r hr mm hmm
  calc
    _ ≤ ∑ q₁ ∈ Qs, ∑ q₂ ∈ Qs, ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, ∑ m ∈ Ms,
        PairPrimeMoment.sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y a :=
      actualSharedLabelSquaredSource_class_extend P cl hg ha₁ ha₂ hcl hG Qs Qs R₁ R₂ hQs hQs hlabel Ms Ns Hs dL dR t ℓ β τ x y a
    _ = ∑ q₂ ∈ Qs, ∑ q₁ ∈ Qs, ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, ∑ m ∈ Mnat,
        PairPrimeMoment.sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y a := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q₂ hq₂
      apply sum_congr rfl
      intro q₁ hq₁
      apply sum_congr rfl
      intro r₁ hr₁
      apply sum_congr rfl
      intro r₂ hr₂
      exact (sharedShort_pnat_image_sum Ms (fun m : ℕ ↦
        PairPrimeMoment.sharedShortFrozenPhysicalSource Δ cl G Ns Hs dL dR m t ℓ q₁ q₂ r₁ r₂ β τ x y a)).symm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro q₂ hq₂
      rw [mul_sum]
      apply sum_le_sum
      intro q₁ hq₁
      exact sharedShortFrozenPhysical_box_le_smoothed hD hC hB Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂
        hΔ ha₁ ha₂ dL.pos dR.pos t.pos ℓ.pos (hQs _ hq₁) (hQs _ hq₂) R₁ R₂ Mnat Cs
        hR₁ hCs hmap' hdiv β τ x y a (hK _ hq₁ _ hq₂) (hW _ hq₁ _ hq₂)

end
end Erdos287.ClassicalDI.SharedShort.Native
