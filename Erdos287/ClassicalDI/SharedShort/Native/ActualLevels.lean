import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WFSupport

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedAuxPrimitive (i z : Dispersion.ActualDensityRoot A e N S T short) : ℕ :=
  i.1.val.1 / Nat.gcd (actualSharedOverlap i z) i.1.val.1

def actualSharedLongPrimitive (i z : Dispersion.ActualDensityRoot A e N S T short) : ℕ :=
  i.1.val.2 / Nat.gcd (actualSharedOverlap i z) i.1.val.2

def actualSharedFixedModulus (i z : Dispersion.ActualDensityRoot A e N S T short) : ℕ :=
  A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedOverlap i z

theorem actualSharedAuxPrimitive_dvd (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedAuxPrimitive i z ∣ i.1.val.1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem actualSharedLongPrimitive_dvd (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedLongPrimitive i z ∣ i.1.val.2 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem actualSharedAuxPrimitive_pos (i z : Dispersion.ActualDensityRoot A e N S T short) :
    0 < actualSharedAuxPrimitive i z := by
  have ha := Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good i.1).1.ne_zero
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ ha)

theorem actualSharedLongPrimitive_pos (i z : Dispersion.ActualDensityRoot A e N S T short) :
    0 < actualSharedLongPrimitive i z := by
  have hr := Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1
  exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hr)

theorem actualSharedPrimitive_factor (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedPrimitive i z = actualSharedAuxPrimitive i z * actualSharedLongPrimitive i z :=
  actualSharedPrimitive_aux_long i z

theorem actualSharedFixedModulus_dvd_reduced_left (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedFixedModulus i z ∣ A.primeSlopes (e (.inl 1)) *
      (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * i.1.val.1 * i.1.val.2) := by
  have hd := Nat.mul_dvd_mul_left
    (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)))
      (Nat.gcd_dvd_left (actualSharedComposite i) (actualSharedComposite z))
  simpa only [actualSharedFixedModulus, actualSharedOverlap, actualSharedComposite, mul_assoc] using hd

theorem actualSharedFixedModulus_dvd_left (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedFixedModulus i z ∣ A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityModulus i := by
  apply (actualSharedFixedModulus_dvd_reduced_left i z).trans
  have hd := dvd_mul_right (A.primeSlopes (e (.inl 1)) *
    (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * i.1.val.1 * i.1.val.2)) short
  simpa only [Dispersion.actualDensityModulus, Dispersion.zeroModeFixedModulus, mul_assoc] using hd

theorem actualSharedDilatedPeriod (i z : Dispersion.ActualDensityRoot A e N S T short) :
    A.primeSlopes (e (.inl 1)) * Nat.lcm (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) =
      actualSharedFixedModulus i z * actualSharedAuxPrimitive i z * actualSharedAuxPrimitive z i *
        (actualSharedLongPrimitive i z * actualSharedLongPrimitive z i * short) := by
  rw [actualSharedPair_period, actualSharedPrimitive_factor i z, actualSharedPrimitive_factor z i]
  unfold actualSharedFixedModulus
  ring

end

end Erdos287.ClassicalDI.SharedShort.Native
