import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorTransport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local instance] lcmNeZero

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

set_option maxHeartbeats 30000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

def actualSharedCommonExpression (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (m n : ℕ) (hm0 : 0 < m) (t h : ℤ) : ℂ := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  letI : NeZero dL := ⟨(sharedCommonLeft_pos d m').ne'⟩
  letI : NeZero dR := ⟨(sharedCommonRight_pos d m').ne'⟩
  letI : NeZero m' := ⟨(Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm0)).ne'⟩
  exact sharedWFFullExpression (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m' n'
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    ((d : ℤ) * actualSharedIntegerBase i z m) t h

theorem actualSharedPairedCRTPhase_eq_common_reciprocal (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (m n : ℕ) (hm0 : 0 < m)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)])
    (hi : Squarefree (actualSharedComposite i)) (hz : Squarefree (actualSharedComposite z))
    (hs : s.Coprime (actualSharedFixedModulus i z)) (t h : ℤ)
    (hgap : ((m / Nat.gcd m n : ℕ) : ℤ) - (n / Nat.gcd m n : ℕ) = (s : ℤ) * t) :
    pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
      (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h = actualSharedCommonExpression i z m n hm0 t h := by
  letI : NeZero (A.primeSlopes (e (.inl 1))) := ⟨(A.primeSlopes_pos _).ne'⟩
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive i z) := ⟨(actualSharedLongPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero (Dispersion.actualDensityModulus i) := Dispersion.actualDensityModulus_neZero i
  letI : NeZero (Dispersion.actualDensityModulus z) := Dispersion.actualDensityModulus_neZero z
  letI : NeZero s := ⟨(Nat.pos_of_mul_pos_left (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  let d := Nat.gcd m n
  let m' := m / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  letI : NeZero d := ⟨(Nat.gcd_pos_of_pos_left n hm0).ne'⟩
  letI : NeZero dL := ⟨(sharedCommonLeft_pos d m').ne'⟩
  letI : NeZero dR := ⟨(sharedCommonRight_pos d m').ne'⟩
  letI : NeZero m' := ⟨(Nat.div_pos (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm0)).ne'⟩
  have hSpec := actualSharedCommonRootSpec_of_support i z m n hm0 hm hn hc hi hz hs t hgap
  rw [actualSharedRootPhase_dilation i z m n hm hn hc h]
  unfold actualSharedRootAddChar
  unfold actualSharedCommonExpression
  exact dilatedCRTAddChar_eq_common_expression (A.primeSlopes (e (.inl 1)))
    (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m' (n / d) d dL dR hc
    (actualSharedIntegerRoot i z m n hc) (actualSharedIntegerMain A e)
    (actualSharedIntegerAux i) (actualSharedIntegerAux z) (actualSharedIntegerBase i z m) t
    (by unfold actualSharedIntegerRoot actualSharedDilatedRoot; rfl)
    (sharedCommonLeft_mul_right d m' (NeZero.ne d)).symm (actualSharedDilatedPeriod i z) hSpec h

end

end Erdos287.ClassicalDI.SharedShort.Native
