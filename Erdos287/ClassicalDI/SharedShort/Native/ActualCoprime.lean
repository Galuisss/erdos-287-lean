import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootAux
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CoprimeData

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedFixedModulus_pos (i z : Dispersion.ActualDensityRoot A e N S T short) :
    0 < actualSharedFixedModulus i z :=
  Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (Dispersion.zeroModeFixedModulus_pos A _))
    (Nat.gcd_pos_of_pos_left _ (actualSharedComposite_pos i))

theorem actualSharedPrimitive_coprime_fixed_of_squarefree (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Squarefree (actualSharedComposite i)) :
    (actualSharedPrimitive i z).Coprime (actualSharedFixedModulus i z) := by
  have hd : actualSharedPrimitive i z ∣ actualSharedComposite i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hfixed := (actualSharedComposite_coprime_fixed i).of_dvd_left hd
  have hg := (Nat.coprime_div_gcd_of_squarefree hi (actualSharedComposite_pos z).ne').of_dvd_right
    (Nat.gcd_dvd_right (actualSharedComposite i) (actualSharedComposite z))
  exact hfixed.mul_right hg

theorem actualSharedAuxLong_coprime (i z : Dispersion.ActualDensityRoot A e N S T short) :
    (actualSharedAuxPrimitive i z).Coprime (actualSharedLongPrimitive i z) := by
  have har := ((Dispersion.actualDensityLabel_good i.1).2.2.2.2.1.of_dvd_left (dvd_mul_right i.1.val.2 short)).of_dvd_right
    (dvd_mul_left i.1.val.1 (preSieveModulus (SieveModel.preCutoff) A.modulus))
  exact (har.symm.of_dvd_left (actualSharedAuxPrimitive_dvd i z)).of_dvd_right (actualSharedLongPrimitive_dvd i z)

theorem actualSharedAuxPrimitive_coprime_short (i z : Dispersion.ActualDensityRoot A e N S T short) :
    (actualSharedAuxPrimitive i z).Coprime short := by
  have hs := ((Dispersion.actualDensityLabel_good i.1).2.2.2.2.1.of_dvd_left (dvd_mul_left short i.1.val.2)).of_dvd_right
    (dvd_mul_left i.1.val.1 (preSieveModulus (SieveModel.preCutoff) A.modulus))
  exact hs.symm.of_dvd_left (actualSharedAuxPrimitive_dvd i z)

theorem actualSharedCoprimeData (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Squarefree (actualSharedComposite i)) (hz : Squarefree (actualSharedComposite z))
    (hs : short.Coprime (actualSharedFixedModulus i z)) :
    SharedWFCoprimeData (actualSharedFixedModulus i z)
      (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
      (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short := by
  have hUV := actualSharedPrimitives_coprime i z
  have hU := actualSharedPrimitive_coprime_fixed_of_squarefree i z hi
  have hV := actualSharedPrimitive_coprime_fixed_of_squarefree z i hz
  have he : actualSharedFixedModulus z i = actualSharedFixedModulus i z := by
    simp only [actualSharedFixedModulus, actualSharedOverlap, Nat.gcd_comm]
  rw [he] at hV
  rw [actualSharedPrimitive_factor i z, actualSharedPrimitive_factor z i] at hUV
  rw [actualSharedPrimitive_factor i z] at hU
  rw [actualSharedPrimitive_factor z i] at hV
  exact sharedWFCoprimeData_of_factors _ _ _ _ _ _ hUV hU hV (actualSharedAuxLong_coprime i z)
    (actualSharedAuxLong_coprime z i) hs.symm (actualSharedAuxPrimitive_coprime_short i z)
      (actualSharedAuxPrimitive_coprime_short z i)

theorem actualSharedUnitData (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : SharedWFCoprimeData (actualSharedFixedModulus i z)
      (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
      (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short) :
    SharedWFUnitData (actualSharedFixedModulus i z)
      (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
      (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short m n :=
  hc.unit_data m n
    (hm.of_dvd_right ((actualSharedAuxPrimitive_dvd i z).trans (actualSharedAux_dvd_modulus i)))
    (hn.of_dvd_right ((actualSharedAuxPrimitive_dvd z i).trans (actualSharedAux_dvd_modulus z)))

end

end Erdos287.ClassicalDI.SharedShort.Native
