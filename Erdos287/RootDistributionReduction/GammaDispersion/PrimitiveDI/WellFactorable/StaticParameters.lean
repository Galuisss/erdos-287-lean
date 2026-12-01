import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullPhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}
  (i z : ActualDensityRoot A e N S T 1)
  (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2)
  (hz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2)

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
    letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
    actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _) = actualDensityResidue i := by
  simp only [actualSharedReducedCoefficient, actualDensityResidue, mul_one]

theorem actualSharedIntegerBase_dynamic (m : ℕ) :
    actualSharedIntegerBase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m =
      actualSharedIntegerBase i z m := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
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

end Erdos287.PairPrimeMoment
