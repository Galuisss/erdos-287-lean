import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenPhysical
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelFrozenSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelFrozenSource

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus sharedShortSquaredKernelSource

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_frozen_physical (Ns Hs : Finset ℕ)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (cl : SharedShortLabelClass)
    (hcl : actualSharedLabelClass l z = cl) {G : ℝ} (hG : (Nat.gcd l.val.1 z.val.1 : ℝ) ≤ G)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    (actualSharedLabelSquaredSource Ns Hs l z dL dR m t ℓ (β l.val.1 z.val.1 t) τ x y scale).re =
      sharedShortFrozenPhysicalSource
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Ns Hs dL dR m t ℓ l.val.1 z.val.1 (l.val.2 / cl.mainLeft) (z.val.2 / cl.mainRight) β τ x y scale := by
  rw [actualSharedLabelSquaredSource_frozen Ns Hs l z cl hcl]
  have hg := congrArg SharedShortLabelClass.overlap hcl
  have ha₁ := congrArg SharedShortLabelClass.auxLeft hcl
  have ha₂ := congrArg SharedShortLabelClass.auxRight hcl
  change actualSharedLabelOverlap l z = cl.overlap at hg
  change Nat.gcd (actualSharedLabelOverlap l z) l.val.1 = cl.auxLeft at ha₁
  change Nat.gcd (actualSharedLabelOverlap l z) z.val.1 = cl.auxRight at ha₂
  rw [hg] at ha₁ ha₂
  have htag : sharedShortAuxClassTag cl G l.val.1 z.val.1 := ⟨ha₁, ha₂, hG⟩
  unfold PairPrimeMoment.sharedShortFrozenLabelSource sharedShortFrozenPhysicalSource sharedShortAuxClassCoefficient
  simp only [ite_eq_left htag]

end
end Erdos287.ClassicalDI.SharedShort.Native
