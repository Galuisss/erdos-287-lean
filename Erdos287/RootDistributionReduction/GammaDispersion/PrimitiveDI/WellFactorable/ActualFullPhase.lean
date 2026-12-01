import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootPhase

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

def actualSharedReciprocalExpression (i z : ActualDensityRoot A e N S T short)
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

theorem actualSharedRootAddChar_eq_full_expression (i z : ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m)
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) (t h : ℤ)
    (S : actualSharedFullRootSpec i z m n hc t) :
    actualSharedRootAddChar i z m n hc h = actualSharedReciprocalExpression i z m n hm t h := by
  letI : NeZero (A.primeSlopes (e (.inl 1))) := ⟨(A.primeSlopes_pos _).ne'⟩
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive i z) := ⟨(actualSharedLongPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero short := ⟨(Nat.pos_of_mul_pos_left (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  unfold actualSharedRootAddChar actualSharedReciprocalExpression
  exact dilatedCRTAddChar_eq_full_expression (A.primeSlopes (e (.inl 1)))
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
    m n (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short hc
    (actualSharedIntegerRoot i z m n hc) (actualSharedIntegerMain A e)
    (actualSharedIntegerAux i) (actualSharedIntegerAux z) (actualSharedIntegerBase i z m) t
    (by unfold actualSharedIntegerRoot actualSharedDilatedRoot; rfl) (actualSharedDilatedPeriod i z) S h

theorem actualSharedPairedCRTPhase_eq_full_reciprocal (i z : ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus z))
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)])
    (hi : Squarefree (actualSharedComposite i)) (hz : Squarefree (actualSharedComposite z))
    (hs : short.Coprime (actualSharedFixedModulus i z)) (t h : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t)
    (hcop : (actualSharedFixedModulus i z *
      (actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z) * n).Coprime
        ((actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * m))
    (hbase : IsUnit (m : ZMod (actualSharedFixedModulus i z))) :
    pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = actualSharedReciprocalExpression i z m n hm0 t h := by
  rw [actualSharedRootPhase_dilation i z m n hm hn hc h]
  exact actualSharedRootAddChar_eq_full_expression i z m n hm0 hc t h
    (actualSharedFullRootSpec_of_support i z m n hm hn hc hi hz hs t ht hcop hbase)

end

end Erdos287.PairPrimeMoment
