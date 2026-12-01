import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortSupport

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

theorem actualSharedPairedCRTPhase_rootShort_support (P : Finset ℕ)
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN (rootShortFactor P f short) i ≠ 0)
    (hz : Dispersion.actualDensityWeight hN (rootShortFactor P f short) z ≠ 0)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hcop : m.Coprime n)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) (t h : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t) :
    pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
      (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h = actualSharedReciprocalExpression i z m n hm0 t h := by
  have hsi := actualSharedWeight_composite_squarefree hN _ i hi
  have hsz := actualSharedWeight_composite_squarefree hN _ z hz
  exact actualSharedPairedCRTPhase_eq_full_reciprocal i z m n hm0 hm hn hc hsi hsz
    (actualSharedShort_coprime_fixed i z (actualSharedRootShortWeight_coprime P hN f i hi)) t h ht
    (actualShared_cross_inverse_coprime i z m n hm hn hsz hcop)
    ((ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hm))

theorem actualSharedPairedCRTPhase_coprimeWF_support
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : Dispersion.ActualDensityRoot A e N S T short)
    (hi : Dispersion.actualDensityWeight hN (coprimeWFFactor f short) i ≠ 0)
    (hz : Dispersion.actualDensityWeight hN (coprimeWFFactor f short) z ≠ 0)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hcop : m.Coprime n)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) (t h : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t) :
    pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
      (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h = actualSharedReciprocalExpression i z m n hm0 t h := by
  have hsi := actualSharedWeight_composite_squarefree hN _ i hi
  have hsz := actualSharedWeight_composite_squarefree hN _ z hz
  exact actualSharedPairedCRTPhase_eq_full_reciprocal i z m n hm0 hm hn hc hsi hsz
    (actualSharedShort_coprime_fixed i z (actualSharedCoprimeWeight_coprime hN f i hi)) t h ht
    (actualShared_cross_inverse_coprime i z m n hm hn hsz hcop)
    ((ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hm))

def sharedShortDifferenceQuotient (short m n : ℕ) : ℤ := ((m : ℤ) - n) / (short : ℤ)

theorem actualSharedDifferenceQuotient_spec (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) (hn : n.Coprime (Dispersion.actualDensityModulus z))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    (m : ℤ) - n = (short : ℤ) * sharedShortDifferenceQuotient short m n := by
  have he := actualInverseCompatibility_implies_wf_modEq i z m n hm hn hc
  have hd : short ∣ Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) :=
    Nat.dvd_gcd (dvd_mul_left short i.1.val.2) (dvd_mul_left short z.1.val.2)
  have hh := Nat.modEq_iff_dvd.mp (he.of_dvd hd).symm
  simpa only [sharedShortDifferenceQuotient, mul_comm] using (Int.ediv_mul_cancel hh).symm

end

end Erdos287.ClassicalDI.SharedShort.Native
