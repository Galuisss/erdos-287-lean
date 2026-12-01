import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullZero
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedPhase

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
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedReciprocalExpression_zero_of_not_coprime (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m) (t h : ℤ) (hcop : ¬m.Coprime n) :
    actualSharedReciprocalExpression i z m n hm t h = 0 := by
  unfold actualSharedReciprocalExpression
  exact @sharedWFFullExpression_zero_of_not_coprime (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short m n
    ⟨(actualSharedFixedModulus_pos i z).ne'⟩ ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
    ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩ ⟨(actualSharedLongPrimitive_pos z i).ne'⟩ ⟨hm.ne'⟩
    (actualSharedIntegerMain A e) (actualSharedIntegerAux i) (actualSharedIntegerAux z)
    (actualSharedIntegerBase i z m) t h hcop

theorem actualSharedReciprocalGatedPhase_zero_of_not_coprime (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (h : ℤ) (hcop : ¬m.Coprime n) : actualSharedReciprocalGatedPhase i z m n h = 0 := by
  unfold actualSharedReciprocalGatedPhase
  split_ifs with hm hu hc
  · exact actualSharedReciprocalExpression_zero_of_not_coprime i z m n hm _ h hcop
  all_goals rfl

end

end Erdos287.ClassicalDI.SharedShort.Native
