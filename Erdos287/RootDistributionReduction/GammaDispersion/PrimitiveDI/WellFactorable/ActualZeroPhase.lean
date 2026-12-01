import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullZero
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedPhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedReciprocalExpression_zero_of_not_coprime (i z : ActualDensityRoot A e N S T short)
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

theorem actualSharedReciprocalGatedPhase_zero_of_not_coprime (i z : ActualDensityRoot A e N S T short)
    (m n : ℕ) (h : ℤ) (hcop : ¬m.Coprime n) : actualSharedReciprocalGatedPhase i z m n h = 0 := by
  unfold actualSharedReciprocalGatedPhase
  split_ifs with hm hu hc
  · exact actualSharedReciprocalExpression_zero_of_not_coprime i z m n hm _ h hcop
  all_goals rfl

end

end Erdos287.PairPrimeMoment
