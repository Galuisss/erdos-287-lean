import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.Compatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualReduced
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualLevels

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedReducedCoefficient

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedBaseModulus (i z : Dispersion.ActualDensityRoot A e N S T short) : ℕ :=
  Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedOverlap i z

theorem actualSharedBaseModulus_pos (i z : Dispersion.ActualDensityRoot A e N S T short) :
    0 < actualSharedBaseModulus i z := by
  apply Nat.mul_pos (Dispersion.zeroModeFixedModulus_pos A (e (.inl 0)))
  exact Nat.gcd_pos_of_pos_left _ (actualSharedComposite_pos i)

theorem actualSharedBaseModulus_symm (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedBaseModulus i z = actualSharedBaseModulus z i := by
  simp only [actualSharedBaseModulus, actualSharedOverlap, Nat.gcd_comm]

theorem actualSharedBaseModulus_dvd_reduced (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedBaseModulus i z ∣ Dispersion.zeroModeFixedModulus A (e (.inl 0)) * i.1.val.1 * i.1.val.2 := by
  have hh := Nat.mul_dvd_mul_left (Dispersion.zeroModeFixedModulus A (e (.inl 0)))
    (Nat.gcd_dvd_left (actualSharedComposite i) (actualSharedComposite z))
  simpa only [actualSharedBaseModulus, actualSharedOverlap, actualSharedComposite, mul_assoc] using hh

theorem actualSharedBaseModulus_dvd (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedBaseModulus i z ∣ Dispersion.actualDensityModulus i := by
  apply (actualSharedBaseModulus_dvd_reduced i z).trans
  simpa only [Dispersion.actualDensityModulus, Dispersion.zeroModeFixedModulus, SieveModel.modulus, mul_assoc] using
    dvd_mul_right (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * i.1.val.1 * i.1.val.2) short

theorem actualSharedBaseModulus_dvd_fixed (i z : Dispersion.ActualDensityRoot A e N S T short) :
    actualSharedBaseModulus i z ∣ actualSharedFixedModulus i z := by
  have h := dvd_mul_left (actualSharedBaseModulus i z) (A.primeSlopes (e (.inl 1)))
  simpa only [actualSharedBaseModulus, actualSharedFixedModulus, mul_assoc] using h

theorem actualSharedPair_gcd (i z : Dispersion.ActualDensityRoot A e N S T short) :
    Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) = actualSharedBaseModulus i z * short := by
  have hfactor (x : Dispersion.ActualDensityRoot A e N S T short) :
      Dispersion.actualDensityModulus x = Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedComposite x * short := by
    simp only [Dispersion.actualDensityModulus, Dispersion.zeroModeFixedModulus, SieveModel.modulus, actualSharedComposite, mul_assoc]
  rw [hfactor i, hfactor z, Nat.gcd_mul_right, Nat.gcd_mul_left]
  rfl

def actualSharedBaseGates (i z : Dispersion.ActualDensityRoot A e N S T short) : PrimitiveBaseGates := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  letI : NeZero z.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z.1).2.2.2.1).ne'⟩
  exact ⟨actualSharedBaseModulus i z, actualSharedBaseModulus i z,
    actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _),
    actualSharedReducedCoefficient z z.1.val.2 (dvd_refl _),
    (actualSharedBaseModulus_pos i z).ne', (actualSharedBaseModulus_pos i z).ne'⟩

theorem actualSharedInverseCompatibility_base (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hs : short.Coprime (actualSharedFixedModulus i z)) (hgap : m ≡ n [MOD short]) :
    (longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) ↔
    longInverseResidue (actualSharedBaseGates i z).leftModulus (actualSharedBaseGates i z).leftCoefficient m ≡
      longInverseResidue (actualSharedBaseGates i z).rightModulus (actualSharedBaseGates i z).rightCoefficient n
        [MOD actualSharedBaseModulus i z] := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  letI : NeZero z.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z.1).2.2.2.1).ne'⟩
  letI : NeZero (actualSharedBaseModulus i z) := ⟨(actualSharedBaseModulus_pos i z).ne'⟩
  have hshort : short ∣ Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) :=
    Nat.dvd_gcd (dvd_mul_left short i.1.val.2) (dvd_mul_left short z.1.val.2)
  have hi := (actualSharedResidue_reduce_main i i.1.val.2 (dvd_refl _)).of_dvd
    (actualSharedBaseModulus_dvd_reduced i z)
  have hz : Dispersion.actualDensityResidue z ≡ actualSharedReducedCoefficient z z.1.val.2 (dvd_refl _)
      [MOD actualSharedBaseModulus i z] :=
    (actualSharedResidue_reduce_main z z.1.val.2 (dvd_refl _)).of_dvd
    (by rw [actualSharedBaseModulus_symm i z]; exact actualSharedBaseModulus_dvd_reduced z i)
  exact sharedWF_inverseCompatibility_reduced_base (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
    (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n (actualSharedBaseModulus i z) short
    (actualSharedPair_gcd i z) (hs.of_dvd_right (actualSharedBaseModulus_dvd_fixed i z)).symm
    ((dvd_mul_left short i.1.val.2).trans (actualDensityWFModulus_dvd i))
    ((dvd_mul_left short z.1.val.2).trans (actualDensityWFModulus_dvd z))
    (actualSharedBaseModulus_dvd i z)
    (by rw [actualSharedBaseModulus_symm i z]; exact actualSharedBaseModulus_dvd z i)
    _ _ hi hz hm hn ((actualDensityResidue_common_wf_class i z).of_dvd hshort) hgap

end

end Erdos287.ClassicalDI.SharedShort.Native
