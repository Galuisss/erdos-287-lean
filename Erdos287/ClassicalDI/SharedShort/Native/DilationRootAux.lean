import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootMain

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedAux_dvd_modulus (i : Dispersion.ActualDensityRoot A e N S T short) :
    i.1.val.1 ∣ Dispersion.actualDensityModulus i := by
  unfold Dispersion.actualDensityModulus
  exact dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left i.1.val.1 _) (i.1.val.2 * short)) _

theorem actualSharedResidue_aux (i : Dispersion.ActualDensityRoot A e N S T short) :
    Dispersion.actualDensityResidue i ≡ A.primeForm (e (.inl 0)) i.2.val [MOD i.1.val.1] := by
  have hi := Dispersion.actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨hi.2.2.2.1.ne'⟩
  simpa only [Dispersion.actualDensityResidue] using canonicalPrimeResidue_mod_aux A (SieveModel.preCutoff) e i.1.val.1
    (i.1.val.2 * short) i.2.val hi.2.1 hi.2.2.2.2.1

theorem actualSharedDilatedRoot_left_aux (i z : Dispersion.ActualDensityRoot A e N S T short) (m n d : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hd : d ∣ i.1.val.1)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    actualSharedDilatedRoot i z m n hc * m ≡
      A.primeSlopes (e (.inl 1)) * A.primeForm (e (.inl 0)) i.2.val [MOD d] := by
  have hD := (hd.trans (actualSharedAux_dvd_modulus i)).trans
    (dvd_mul_left (Dispersion.actualDensityModulus i) (A.primeSlopes (e (.inl 1))))
  exact ((actualSharedDilatedRoot_left i z m n hm hc).of_dvd hD).trans
    ((actualSharedResidue_aux i).of_dvd hd |>.mul_left (A.primeSlopes (e (.inl 1))))

theorem actualSharedDilatedRoot_right_aux (i z : Dispersion.ActualDensityRoot A e N S T short) (m n d : ℕ)
    (hn : n.Coprime (Dispersion.actualDensityModulus z)) (hd : d ∣ z.1.val.1)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    actualSharedDilatedRoot i z m n hc * n ≡
      A.primeSlopes (e (.inl 1)) * A.primeForm (e (.inl 0)) z.2.val [MOD d] := by
  have hD := (hd.trans (actualSharedAux_dvd_modulus z)).trans
    (dvd_mul_left (Dispersion.actualDensityModulus z) (A.primeSlopes (e (.inl 1))))
  exact ((actualSharedDilatedRoot_right i z m n hn hc).of_dvd hD).trans
    ((actualSharedResidue_aux z).of_dvd hd |>.mul_left (A.primeSlopes (e (.inl 1))))

theorem actualSharedDilatedRoot_cast_left (i z : Dispersion.ActualDensityRoot A e N S T short) (m n d : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i))
    (hd : d ∣ A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityModulus i) (hu : IsUnit (m : ZMod d))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    (actualSharedDilatedRoot i z m n hc : ZMod d) =
      ((A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityResidue i : ℕ) : ZMod d) * (m : ZMod d)⁻¹ := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ d).mpr ((actualSharedDilatedRoot_left i z m n hm hc).of_dvd hd)
  simp only [Nat.cast_mul] at he
  calc
    _ = (actualSharedDilatedRoot i z m n hc : ZMod d) * ((m : ZMod d) * (m : ZMod d)⁻¹) := by
      rw [ZMod.mul_inv_of_unit _ hu, mul_one]
    _ = ((actualSharedDilatedRoot i z m n hc : ZMod d) * (m : ZMod d)) * (m : ZMod d)⁻¹ := by ring
    _ = _ := by rw [he, Nat.cast_mul]

end

end Erdos287.ClassicalDI.SharedShort.Native
