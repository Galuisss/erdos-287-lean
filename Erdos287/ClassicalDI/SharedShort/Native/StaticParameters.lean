import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}
  (i z : Dispersion.ActualDensityRoot A e N S T 1)
  (hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2)
  (hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2)

theorem actualSharedComposite_dynamic : actualSharedComposite (actualSharedDynamicRoot i hi) = actualSharedComposite i := rfl

theorem actualSharedOverlap_dynamic :
    actualSharedOverlap (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedOverlap i z := rfl

theorem actualSharedPrimitive_dynamic :
    actualSharedPrimitive (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedPrimitive i z := rfl

theorem actualSharedAuxPrimitive_dynamic :
    actualSharedAuxPrimitive (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedAuxPrimitive i z := rfl

theorem actualSharedLongPrimitive_dynamic :
    actualSharedLongPrimitive (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedLongPrimitive i z := rfl

theorem actualSharedFixedModulus_dynamic :
    actualSharedFixedModulus (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedFixedModulus i z := rfl

theorem actualSharedBaseModulus_dynamic :
    actualSharedBaseModulus (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedBaseModulus i z := rfl

theorem actualSharedIntegerAux_dynamic : actualSharedIntegerAux (actualSharedDynamicRoot i hi) = actualSharedIntegerAux i := rfl

attribute [local irreducible] actualSharedFixedModulus actualSharedAuxPrimitive
  actualSharedLongPrimitive actualSharedReducedCoefficient

theorem actualSharedReducedCoefficient_static :
    letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
    actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _) = Dispersion.actualDensityResidue i := by
  simp only [actualSharedReducedCoefficient, Dispersion.actualDensityResidue, mul_one]

theorem actualSharedIntegerBase_dynamic (m : ℕ) :
    actualSharedIntegerBase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m =
      actualSharedIntegerBase i z m := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  have hr : actualSharedReducedCoefficient (actualSharedDynamicRoot i hi) i.1.val.2 (dvd_refl _) =
      actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _) :=
    (actualSharedReducedCoefficient_dynamic i hi).trans (actualSharedReducedCoefficient_static i).symm
  unfold actualSharedIntegerBase actualSharedFrozenBaseRoot
  rw [actualSharedFixedModulus_dynamic i z hi hz]
  change ((reciprocalBaseCoordinate (actualSharedFixedModulus i z) (A.primeSlopes (e (.inl 1)))
      (actualSharedReducedCoefficient (actualSharedDynamicRoot i hi) i.1.val.2 (dvd_refl _)) m).val : ℤ) =
    ((reciprocalBaseCoordinate (actualSharedFixedModulus i z) (A.primeSlopes (e (.inl 1)))
      (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) m).val : ℤ)
  exact congrArg (fun c : ℕ ↦ ((reciprocalBaseCoordinate (actualSharedFixedModulus i z)
    (A.primeSlopes (e (.inl 1))) c m).val : ℤ)) hr

end

end Erdos287.ClassicalDI.SharedShort.Native
