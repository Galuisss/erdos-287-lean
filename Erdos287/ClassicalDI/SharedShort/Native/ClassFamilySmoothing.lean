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
import Erdos287.ClassicalDI.SharedShort.Native.LabelPositiveExtension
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
import Erdos287.ClassicalDI.SharedShort.Native.ClassSourceSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassSourceSmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPositiveFamily

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus actualSharedLabelSquaredSource
  PairPrimeMoment.sharedShortFrozenPhysicalSource sharedShortFrozenSmoothedSource sharedShortFrozenSmoothedFamily

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_class_family_smooth
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hcl : ∀ p ∈ P, actualSharedLabelClass p.1 p.2 = cl) {G : ℝ}
    (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ G)
    (Qs R₁ R₂ : Finset ℕ) (hQs : ∀ q ∈ Qs, 0 < q)
    (hlabel : ∀ p ∈ P, actualSharedDividedLabelPair cl.mainLeft cl.mainRight p ∈ (Qs ×ˢ Qs) ×ˢ (R₁ ×ˢ R₂))
    (Ms : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ) (Kt : ℕ) (dL dR ℓ : ℕ+)
    {D C B : ℝ} (hD : 0 < D) (hC : 0 < C) (hB : 0 ≤ B) (Cs : Finset ℕ+)
    (hR₁ : ∀ r ∈ R₁, D ≤ (r : ℝ) ∧ (r : ℝ) ≤ 4 * D)
    (hCs : ∀ c ∈ Cs, C ≤ (c : ℝ) ∧ (c : ℝ) ≤ 8 * C)
    (hmap : ∀ r ∈ R₂, ∀ m ∈ Ms, r * m ∈ Cs.image (fun c : ℕ+ ↦ (c : ℕ)))
    (hdiv : ∀ c ∈ Cs, (c.val.divisors.card : ℝ) ≤ B)
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (hK : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂), p.1 * p.2 ∈ K)
    (hW : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
        (a * t) * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ t ∈ Icc 1 Kt, ∑ p ∈ P, ∑ m ∈ Ms, (actualSharedLabelSquaredSource Ns Hs p.1 p.2 dL dR m t ℓ
      (β p.1.val.1 p.2.val.1 t) τ x y (a * t)).re) ≤
      B * (‖sharedShortFrozenSmoothedFamily D C
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Qs K Kt ℓ Ns Hs W dL dR β τ x y a‖ +
      ‖sharedShortFrozenSmoothedFamily D (2 * C)
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Qs K Kt ℓ Ns Hs W dL dR β τ x y a‖) := by
  let Δ := A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap
  have hΔ : 0 < Δ := Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (Dispersion.zeroModeFixedModulus_pos A _)) hg
  have hn₁ := sharedShortFrozenSmoothedFamily_norm_sum hD C Δ cl G Qs K Kt ℓ Ns Hs W dL dR
    hΔ ha₁ ha₂ dL.pos dR.pos ℓ.pos hQs β τ x y a hK hW
  have hn₂ := sharedShortFrozenSmoothedFamily_norm_sum hD (2 * C) Δ cl G Qs K Kt ℓ Ns Hs W dL dR
    hΔ ha₁ ha₂ dL.pos dR.pos ℓ.pos hQs β τ x y a hK hW
  let F (q₁ q₂ t : ℕ) :=
    ‖sharedShortFrozenSmoothedSource D C Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t)‖ +
      ‖sharedShortFrozenSmoothedSource D (2 * C) Δ cl G Ns Hs K W dL dR t ℓ q₁ q₂ β τ x y (a * t)‖
  calc
    _ ≤ ∑ t ∈ Icc 1 Kt, B * ∑ q₂ ∈ Qs, ∑ q₁ ∈ Qs, F q₁ q₂ t := by
      apply sum_le_sum
      intro t ht
      exact actualSharedLabelSquaredSource_class_smooth P cl hg ha₁ ha₂ hcl hG Qs R₁ R₂ hQs hlabel
        Ms Ns Hs K W dL dR ⟨t, (mem_Icc.mp ht).1⟩ ℓ hD hC hB Cs hR₁ hCs hmap hdiv β τ x y (a * t)
        (fun q₁ hq₁ q₂ hq₂ ↦ hK q₁ hq₁ q₂ hq₂ t ht) (fun q₁ hq₁ q₂ hq₂ ↦ hW q₁ hq₁ q₂ hq₂ t ht)
    _ = B * ∑ q₂ ∈ Qs, ∑ q₁ ∈ Qs, ∑ t ∈ Icc 1 Kt, F q₁ q₂ t := by
      rw [← mul_sum]
      apply congrArg (fun z : ℝ ↦ B * z)
      calc
        _ = ∑ q₂ ∈ Qs, ∑ t ∈ Icc 1 Kt, ∑ q₁ ∈ Qs, F q₁ q₂ t := sum_comm
        _ = _ := sum_congr rfl (fun q₂ hq₂ ↦ sum_comm)
    _ = _ := by
      dsimp only [F]
      simp only [sum_add_distrib]
      rw [hn₁, hn₂]

end
end Erdos287.ClassicalDI.SharedShort.Native
