import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCoprime
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FrozenBaseRoot

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedIntegerMain (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) : ℤ :=
  (A.primeSlopes (e (.inl 1)) : ℤ) - A.primeSlopes (e (.inl 0))

def actualSharedIntegerAux (i : Dispersion.ActualDensityRoot A e N S T short) : ℤ :=
  ((A.primeSlopes (e (.inl 1)) * A.primeForm (e (.inl 0)) i.2.val : ℕ) : ℤ)

def actualSharedIntegerBase (i z : Dispersion.ActualDensityRoot A e N S T short) (m : ℕ) : ℤ :=
  (actualSharedFrozenBaseRoot i z m).val

def actualSharedIntegerRoot (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) : ℤ :=
  (actualSharedDilatedRoot i z m n hc : ℤ)

def actualSharedFullRootSpec (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) (t : ℤ) : Prop :=
  SharedWFFullRootSpec (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short m n
    (actualSharedIntegerRoot i z m n hc) (actualSharedIntegerMain A e)
    (actualSharedIntegerAux i) (actualSharedIntegerAux z) (actualSharedIntegerBase i z m) t

theorem actualSharedFullRootSpec_of_support (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)])
    (hi : Squarefree (actualSharedComposite i)) (hz : Squarefree (actualSharedComposite z))
    (hs : short.Coprime (actualSharedFixedModulus i z)) (t : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t)
    (hcop : (actualSharedFixedModulus i z *
      (actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z) * n).Coprime
        ((actualSharedAuxPrimitive z i * actualSharedLongPrimitive z i) * m))
    (hbase : IsUnit (m : ZMod (actualSharedFixedModulus i z))) :
    actualSharedFullRootSpec i z m n hc t := by
  have hd := actualSharedCoprimeData i z hi hz hs
  have hu := actualSharedUnitData i z m n hm hn hd
  unfold actualSharedFullRootSpec
  refine ⟨hd.fixed, hd.left, hd.right, hd.long, ht, hcop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu.left, hu.right, hu.base, hbase⟩
  · have he := actualSharedDilatedRoot_left_main i z m n (actualSharedLongPrimitive i z * short) hm
      (Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd i z) short) hc
    simpa only [actualSharedIntegerRoot, actualSharedIntegerMain, Int.cast_natCast, Int.cast_sub, Nat.cast_mul] using he
  · have he := actualSharedDilatedRoot_right_main i z m n (actualSharedLongPrimitive z i * short) hn
      (Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd z i) short) hc
    simpa only [actualSharedIntegerRoot, actualSharedIntegerMain, Int.cast_natCast, Int.cast_sub, Nat.cast_mul] using he
  · have he := (ZMod.natCast_eq_natCast_iff _ _ (actualSharedAuxPrimitive i z)).mpr
      (actualSharedDilatedRoot_left_aux i z m n (actualSharedAuxPrimitive i z) hm (actualSharedAuxPrimitive_dvd i z) hc)
    simpa only [actualSharedIntegerRoot, actualSharedIntegerAux, Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using he
  · have he := (ZMod.natCast_eq_natCast_iff _ _ (actualSharedAuxPrimitive z i)).mpr
      (actualSharedDilatedRoot_right_aux i z m n (actualSharedAuxPrimitive z i) hn (actualSharedAuxPrimitive_dvd z i) hc)
    simpa only [actualSharedIntegerRoot, actualSharedIntegerAux, Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using he
  · letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
    simpa only [actualSharedIntegerRoot, actualSharedIntegerBase, Int.cast_natCast, ZMod.natCast_zmod_val] using
      actualSharedDilatedRoot_cast_base i z m n hm hbase hc
  · exact (ZMod.isUnit_iff_coprime _ _).mpr (hm.of_dvd_right
      ((Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd i z) short).trans (actualDensityWFModulus_dvd i)))
  · exact (ZMod.isUnit_iff_coprime _ _).mpr (hn.of_dvd_right
      ((Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd z i) short).trans (actualDensityWFModulus_dvd z)))

end

end Erdos287.ClassicalDI.SharedShort.Native
