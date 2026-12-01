import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelFrozenSource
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelSource
import Erdos287.ClassicalDI.SharedShort.Native.LabelClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.NaturalSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.MappedArithmetic

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus sharedShortSquaredKernelSource

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_frozen (Ns Hs : Finset ℕ)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (cl : SharedShortLabelClass)
    (hcl : actualSharedLabelClass l z = cl) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ β τ x y scale).re =
      sharedShortFrozenLabelSource
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl Ns Hs dL dR m t ℓ l.val.1 z.val.1 l.val.2 z.val.2 β τ x y scale := by
  have hg := congrArg SharedShortLabelClass.overlap hcl
  have ha₁ := congrArg SharedShortLabelClass.auxLeft hcl
  have ha₂ := congrArg SharedShortLabelClass.auxRight hcl
  have hb₁ := congrArg SharedShortLabelClass.mainLeft hcl
  have hb₂ := congrArg SharedShortLabelClass.mainRight hcl
  change actualSharedLabelOverlap l z = cl.overlap at hg
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.1 = cl.auxLeft at ha₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.1 = cl.auxRight at ha₂
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.2 = cl.mainLeft at hb₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.2 = cl.mainRight at hb₂
  rw [hg] at ha₁ ha₂ hb₁ hb₂
  have hov : actualSharedLabelOverlap z l = actualSharedLabelOverlap l z := Nat.gcd_comm _ _
  have hdiv₁ : cl.auxLeft ∣ l.val.1 := ha₁ ▸ Nat.gcd_dvd_right _ _
  have hdiv₂ : cl.auxRight ∣ z.val.1 := ha₂ ▸ Nat.gcd_dvd_right _ _
  have hJ : actualSharedLabelExpandedClassPeriod l z dL dR =
      sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl.auxLeft cl.auxRight dL dR l.val.1 z.val.1 := by
    rw [sharedShortMappedClassPeriod_eq _ _ _ _ _ _ _ hdiv₁ hdiv₂]
    simp only [actualSharedLabelExpandedClassPeriod, actualSharedLabelFixedModulus,
      actualSharedLabelAuxPrimitive, hov, hg, ha₁, ha₂]
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  unfold actualSharedLabelSquaredSource sharedShortFrozenLabelSource
  rw [← hJ]
  have hC : (z.val.2 / cl.mainRight) * m = (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m : ℕ) := by
    simp only [sharedWFNativeC, PNat.mk_coe, actualSharedLabelLongPrimitive, hov, hg, hb₂]
  have hV : (z.val.1 / cl.auxRight) * dL = (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL) : ℕ) := by
    simp only [sharedWFNativeV, PNat.mk_coe, actualSharedLabelAuxPrimitive, hov, hg, ha₂]
  rw [hC, hV, sharedShortNatSquaredSource_eq]
  simp only [actualSharedLabelFixedModulus, actualSharedLabelAuxPrimitive,
    actualSharedLabelLongPrimitive, hg, ha₁, hb₁]

end
end Erdos287.ClassicalDI.SharedShort.Native
