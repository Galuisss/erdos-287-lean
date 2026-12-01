import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootClasses

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedDilatedRoot_right (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    actualSharedDilatedRoot i z m n hc * n ≡
      A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityResidue z
        [MOD A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityModulus z] := by
  have he := ((mergedRootResidue_spec (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) _ _ hc).2.mul_right n).trans
    (longInverseResidue_spec (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n (Dispersion.actualDensityResidue_coprime z) hn)
  simpa only [actualSharedDilatedRoot, Nat.mul_assoc] using he.mul_left' (A.primeSlopes (e (.inl 1)))

theorem actualSharedDilatedRoot_left_main (i z : Dispersion.ActualDensityRoot A e N S T short) (m n d : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hd : d ∣ i.1.val.2 * short)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    ((actualSharedDilatedRoot i z m n hc * m : ℕ) : ZMod d) =
      (A.primeSlopes (e (.inl 1)) : ZMod d) - A.primeSlopes (e (.inl 0)) := by
  have hD : d ∣ Dispersion.actualDensityModulus i := hd.trans (actualDensityWFModulus_dvd i)
  have he := (actualSharedDilatedRoot_left i z m n hm hc).of_dvd
    (hD.trans (dvd_mul_left (Dispersion.actualDensityModulus i) (A.primeSlopes (e (.inl 1)))))
  exact ((ZMod.natCast_eq_natCast_iff _ _ d).mpr he).trans (actualSharedScaledResidue_main i d hd)

theorem actualSharedDilatedRoot_right_main (i z : Dispersion.ActualDensityRoot A e N S T short) (m n d : ℕ)
    (hn : n.Coprime (Dispersion.actualDensityModulus z)) (hd : d ∣ z.1.val.2 * short)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    ((actualSharedDilatedRoot i z m n hc * n : ℕ) : ZMod d) =
      (A.primeSlopes (e (.inl 1)) : ZMod d) - A.primeSlopes (e (.inl 0)) := by
  have hD : d ∣ Dispersion.actualDensityModulus z := hd.trans (actualDensityWFModulus_dvd z)
  have he := (actualSharedDilatedRoot_right i z m n hn hc).of_dvd
    (hD.trans (dvd_mul_left (Dispersion.actualDensityModulus z) (A.primeSlopes (e (.inl 1)))))
  exact ((ZMod.natCast_eq_natCast_iff _ _ d).mpr he).trans (actualSharedScaledResidue_main z d hd)

end

end Erdos287.ClassicalDI.SharedShort.Native
