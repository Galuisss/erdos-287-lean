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
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelLevels

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelSquaredSource (Ns Hs : Finset ℕ)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℂ := by
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  exact sharedShortSquaredKernelSource (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m)
    (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL))
    (actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR)) (actualSharedLabelLongPrimitive l z)
    Ns Hs (t * ℓ * actualSharedLabelExpandedClassPeriod l z dL dR) (actualSharedLabelExpandedClassPeriod l z dL dR)
    β τ x y scale

theorem actualSharedExpandedSquaredSource_eq_label (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ β τ x y scale =
      actualSharedLabelSquaredSource Ns Hs i.1 z.1 dL dR m t ℓ β τ x y scale := rfl

theorem actualSharedLabelSquaredSource_re_nonneg (Ns Hs : Finset ℕ)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ β τ x y scale).re := by
  letI : NeZero (actualSharedLabelAuxPrimitive z l) := ⟨(actualSharedLabelAuxPrimitive_pos z l).ne'⟩
  letI : NeZero (actualSharedLabelLongPrimitive z l) := ⟨(actualSharedLabelLongPrimitive_pos z l).ne'⟩
  unfold actualSharedLabelSquaredSource
  exact sharedShortSquaredKernelSource_re_nonneg
    (sharedWFNativeC (actualSharedLabelLongPrimitive z l) m) (sharedWFNativeV (actualSharedLabelAuxPrimitive z l * dL))
    (actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR)) (actualSharedLabelLongPrimitive l z)
    Ns Hs (t * ℓ) (actualSharedLabelExpandedClassPeriod l z dL dR) (Nat.mul_pos ht hℓ)
    (actualSharedLabelExpandedClassPeriod_pos l z dL dR) β τ x y scale

end
end Erdos287.ClassicalDI.SharedShort.Native
