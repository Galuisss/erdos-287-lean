import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonDivisorSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullData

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
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

def actualSharedCommonRootSpec (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m n : ℕ)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) (t : ℤ) : Prop := by
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  exact SharedWFFullRootSpec (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m' n'
    ((d : ℤ) * actualSharedIntegerRoot i z m n hc) (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    ((d : ℤ) * actualSharedIntegerBase i z m) t

theorem actualSharedCommonRootSpec_of_support (i z : Dispersion.ActualDensityRoot A e N Aux WF s)
    (m n : ℕ) (hm0 : 0 < m)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)])
    (hi : Squarefree (actualSharedComposite i)) (hz : Squarefree (actualSharedComposite z))
    (hs : s.Coprime (actualSharedFixedModulus i z)) (t : ℤ)
    (hgap : ((m / Nat.gcd m n : ℕ) : ℤ) - (n / Nat.gcd m n : ℕ) = (s : ℤ) * t) :
    actualSharedCommonRootSpec i z m n hc t := by
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  let d := Nat.gcd m n
  let m' := m / d
  let n' := n / d
  let dL := sharedCommonLeft d m'
  let dR := sharedCommonRight d m'
  have hsup := actualSharedGcdReduced_support i z m n hm0 hm hn
  have hd0 : d ≠ 0 := hsup.1.ne'
  have hm' : m'.Coprime (Dispersion.actualDensityModulus i) := hsup.2.1
  have hn' : n'.Coprime (Dispersion.actualDensityModulus z) := hsup.2.2.1
  have hmn : m'.Coprime n' := hsup.2.2.2.1
  have hL := hsup.2.2.2.2.of_dvd_left (sharedCommonLeft_dvd d m' hd0)
  have hR := hsup.2.2.2.2.of_dvd_left (sharedCommonRight_dvd d m' hd0)
  have hmEq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hnEq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hbase : IsUnit (m : ZMod (actualSharedFixedModulus i z)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hm)
  unfold actualSharedCommonRootSpec
  apply sharedCommonExpanded_fullRootSpec
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s m' n' d dL dR
    (actualSharedCoprimeData i z hi hz hs) (sharedCommonLeft_mul_right d m' hd0).symm hL hR
    (sharedCommonLeft_coprime_right d m')
    (sharedCommonLeft_coprime_of_coprime d m' n' hmn) (sharedCommonRight_coprime d m')
    (actualSharedIntegerRoot i z m n hc) (actualSharedIntegerMain A e)
    (actualSharedIntegerAux i) (actualSharedIntegerAux z) (actualSharedIntegerBase i z m) t hgap
    (actualShared_cross_inverse_coprime i z m' n' hm' hn' hz hmn)
  · rw [hmEq]
    have he := actualSharedDilatedRoot_left_main i z m n (actualSharedLongPrimitive i z * s) hm
      (Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd i z) s) hc
    simpa only [actualSharedIntegerRoot, actualSharedIntegerMain, Int.cast_natCast, Int.cast_sub, Nat.cast_mul] using he
  · rw [hnEq]
    have he := actualSharedDilatedRoot_right_main i z m n (actualSharedLongPrimitive z i * s) hn
      (Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd z i) s) hc
    simpa only [actualSharedIntegerRoot, actualSharedIntegerMain, Int.cast_natCast, Int.cast_sub, Nat.cast_mul] using he
  · rw [hmEq]
    have he := (ZMod.natCast_eq_natCast_iff _ _ (actualSharedAuxPrimitive i z)).mpr
      (actualSharedDilatedRoot_left_aux i z m n (actualSharedAuxPrimitive i z) hm (actualSharedAuxPrimitive_dvd i z) hc)
    simpa only [actualSharedIntegerRoot, actualSharedIntegerAux, Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using he
  · rw [hnEq]
    have he := (ZMod.natCast_eq_natCast_iff _ _ (actualSharedAuxPrimitive z i)).mpr
      (actualSharedDilatedRoot_right_aux i z m n (actualSharedAuxPrimitive z i) hn (actualSharedAuxPrimitive_dvd z i) hc)
    simpa only [actualSharedIntegerRoot, actualSharedIntegerAux, Int.cast_natCast, Int.cast_mul, Nat.cast_mul] using he
  · letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
    simpa only [actualSharedIntegerRoot, actualSharedIntegerBase, Int.cast_natCast, ZMod.natCast_zmod_val] using
      actualSharedDilatedRoot_cast_base i z m n hm hbase hc
  · exact (ZMod.isUnit_iff_coprime _ _).mpr (hm'.of_dvd_right
      ((Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd i z) s).trans (actualDensityWFModulus_dvd i)))
  · exact (ZMod.isUnit_iff_coprime _ _).mpr (hn'.of_dvd_right
      ((Nat.mul_dvd_mul_right (actualSharedLongPrimitive_dvd z i) s).trans (actualDensityWFModulus_dvd z)))
  · exact hm'.of_dvd_right ((actualSharedAuxPrimitive_dvd i z).trans (actualSharedAux_dvd_modulus i))
  · exact hn'.of_dvd_right ((actualSharedAuxPrimitive_dvd z i).trans (actualSharedAux_dvd_modulus z))
  · exact (ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m' hm')

end

end Erdos287.ClassicalDI.SharedShort.Native
