import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticParameters

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

def actualSharedStaticPeriod (i z : Dispersion.ActualDensityRoot A e N S T 1) (short : ℕ) : ℕ :=
  actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * short

def actualSharedStaticExpression (i z : Dispersion.ActualDensityRoot A e N S T 1) (short m n : ℕ)
    (hm : 0 < m) (t h : ℤ) : ℂ := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  exact sharedWFFullExpression (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short m n
    (actualSharedIntegerMain A e) (actualSharedIntegerAux i) (actualSharedIntegerAux z)
    (actualSharedIntegerBase i z m) t h

theorem actualSharedPair_period_dynamic (i z : Dispersion.ActualDensityRoot A e N S T 1) (short : ℕ)
    (hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2) :
    Nat.lcm (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi)) (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz)) =
      actualSharedStaticPeriod i z short := by
  rw [actualSharedPair_period]
  simp only [actualSharedOverlap_dynamic, actualSharedPrimitive_dynamic]
  unfold actualSharedStaticPeriod actualSharedBaseModulus
  ring

theorem actualSharedReciprocalExpression_dynamic (i z : Dispersion.ActualDensityRoot A e N S T 1) (short m n : ℕ)
    (hi : Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2) (hm : 0 < m) (t h : ℤ) :
    actualSharedReciprocalExpression (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n hm t h =
      actualSharedStaticExpression i z short m n hm t h := by
  unfold actualSharedReciprocalExpression actualSharedStaticExpression
  simp only [actualSharedFixedModulus_dynamic, actualSharedAuxPrimitive_dynamic,
    actualSharedLongPrimitive_dynamic, actualSharedIntegerAux_dynamic, actualSharedIntegerBase_dynamic]

end

end Erdos287.ClassicalDI.SharedShort.Native
