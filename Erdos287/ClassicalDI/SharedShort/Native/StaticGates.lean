import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseGatedPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot actualSharedReciprocalExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

theorem actualSharedBaseGates_dynamic (i z : Dispersion.ActualDensityRoot A e N S T 1) (short : ℕ)
    (hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2) :
    actualSharedBaseGates (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) = actualSharedBaseGates i z := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  letI : NeZero z.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z.1).2.2.2.1).ne'⟩
  unfold actualSharedBaseGates
  simp only [actualSharedBaseModulus_dynamic, actualSharedReducedCoefficient_static]
  congr 1
  · change actualSharedReducedCoefficient (actualSharedDynamicRoot i hi) i.1.val.2 (dvd_refl _) = Dispersion.actualDensityResidue i
    exact actualSharedReducedCoefficient_dynamic i hi
  · change actualSharedReducedCoefficient (actualSharedDynamicRoot z hz) z.1.val.2 (dvd_refl _) = Dispersion.actualDensityResidue z
    exact actualSharedReducedCoefficient_dynamic z hz

theorem actualSharedFixedBaseGate_dynamic (i z : Dispersion.ActualDensityRoot A e N S T 1) (short m n : ℕ)
    (hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2) :
    actualSharedFixedBaseGate (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n ↔
      actualSharedFixedBaseGate i z m n := by
  simp only [actualSharedFixedBaseGate, actualSharedBaseModulus_dynamic, actualSharedBaseGates_dynamic]

def actualSharedStaticGatedExpression (i z : Dispersion.ActualDensityRoot A e N S T 1) (short m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m ≡ n [MOD short] then
      if actualSharedFixedBaseGate i z m n then
        actualSharedStaticExpression i z short m n hm (sharedShortDifferenceQuotient short m n) h
      else 0
    else 0
  else 0

theorem actualSharedBaseGatedPhase_dynamic (i z : Dispersion.ActualDensityRoot A e N S T 1) (short m n : ℕ)
    (hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2) (h : ℤ) :
    actualSharedBaseGatedPhase (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n h =
      actualSharedStaticGatedExpression i z short m n h := by
  unfold actualSharedBaseGatedPhase actualSharedStaticGatedExpression
  simp only [actualSharedFixedBaseGate_dynamic, actualSharedReciprocalExpression_dynamic]

end

end Erdos287.ClassicalDI.SharedShort.Native
