import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootPhase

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

def actualSharedReciprocalExpression (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m) (t h : ℤ) : ℂ := by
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

theorem actualSharedRootAddChar_eq_full_expression (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) (t h : ℤ)
    (S : actualSharedFullRootSpec i z m n hc t) :
    actualSharedRootAddChar i z m n hc h = actualSharedReciprocalExpression i z m n hm t h := by
  letI : NeZero (A.primeSlopes (e (.inl 1))) := ⟨(A.primeSlopes_pos _).ne'⟩
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive i z) := ⟨(actualSharedLongPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero short := ⟨(Nat.pos_of_mul_pos_left (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  unfold actualSharedRootAddChar actualSharedReciprocalExpression
  exact dilatedCRTAddChar_eq_full_expression (A.primeSlopes (e (.inl 1)))
    (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z)
    m n (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short hc
    (actualSharedIntegerRoot i z m n hc) (actualSharedIntegerMain A e)
    (actualSharedIntegerAux i) (actualSharedIntegerAux z) (actualSharedIntegerBase i z m) t
    (by unfold actualSharedIntegerRoot actualSharedDilatedRoot; rfl) (actualSharedDilatedPeriod i z) S h

theorem actualSharedPairedCRTPhase_eq_full_reciprocal (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)])
    (hi : Squarefree (actualSharedComposite i)) (hz : Squarefree (actualSharedComposite z))
    (hs : short.Coprime (actualSharedFixedModulus i z)) (t h : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t)
    (hcop : (actualSharedFixedModulus i z *
      (actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z) * n).Coprime
        ((actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * m))
    (hbase : IsUnit (m : ZMod (actualSharedFixedModulus i z))) :
    pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
      (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h = actualSharedReciprocalExpression i z m n hm0 t h := by
  rw [actualSharedRootPhase_dilation i z m n hm hn hc h]
  exact actualSharedRootAddChar_eq_full_expression i z m n hm0 hc t h
    (actualSharedFullRootSpec_of_support i z m n hm hn hc hi hz hs t ht hcop hbase)

end

end Erdos287.ClassicalDI.SharedShort.Native
