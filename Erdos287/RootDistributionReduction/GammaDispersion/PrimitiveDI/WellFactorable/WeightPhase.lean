import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortSupport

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

theorem actualSharedPairedCRTPhase_rootShort_support (P : Finset ℕ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : ActualDensityRoot A e N S T short)
    (hi : actualDensityWeight hN (rootShortFactor P f short) i ≠ 0)
    (hz : actualDensityWeight hN (rootShortFactor P f short) z ≠ 0)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus z))
    (hcop : m.Coprime n)
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) (t h : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t) :
    pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = actualSharedReciprocalExpression i z m n hm0 t h := by
  have hsi := actualSharedWeight_composite_squarefree hN _ i hi
  have hsz := actualSharedWeight_composite_squarefree hN _ z hz
  exact actualSharedPairedCRTPhase_eq_full_reciprocal i z m n hm0 hm hn hc hsi hsz
    (actualSharedShort_coprime_fixed i z (actualSharedRootShortWeight_coprime P hN f i hi)) t h ht
    (actualShared_cross_inverse_coprime i z m n hm hn hsz hcop)
    ((ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hm))

theorem actualSharedPairedCRTPhase_coprimeWF_support
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (i z : ActualDensityRoot A e N S T short)
    (hi : actualDensityWeight hN (coprimeWFFactor f short) i ≠ 0)
    (hz : actualDensityWeight hN (coprimeWFFactor f short) z ≠ 0)
    (m n : ℕ) (hm0 : 0 < m) (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus z))
    (hcop : m.Coprime n)
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) (t h : ℤ)
    (ht : (m : ℤ) - n = (short : ℤ) * t) :
    pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = actualSharedReciprocalExpression i z m n hm0 t h := by
  have hsi := actualSharedWeight_composite_squarefree hN _ i hi
  have hsz := actualSharedWeight_composite_squarefree hN _ z hz
  exact actualSharedPairedCRTPhase_eq_full_reciprocal i z m n hm0 hm hn hc hsi hsz
    (actualSharedShort_coprime_fixed i z (actualSharedCoprimeWeight_coprime hN f i hi)) t h ht
    (actualShared_cross_inverse_coprime i z m n hm hn hsz hcop)
    ((ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hm))

def sharedShortDifferenceQuotient (short m n : ℕ) : ℤ := ((m : ℤ) - n) / (short : ℤ)

theorem actualSharedDifferenceQuotient_spec (i z : ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus z))
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) :
    (m : ℤ) - n = (short : ℤ) * sharedShortDifferenceQuotient short m n := by
  have he := actualInverseCompatibility_implies_wf_modEq i z m n hm hn hc
  have hd : short ∣ Nat.gcd (actualDensityWFModulus i) (actualDensityWFModulus z) :=
    Nat.dvd_gcd (dvd_mul_left short i.1.val.2) (dvd_mul_left short z.1.val.2)
  have hh := Nat.modEq_iff_dvd.mp (he.of_dvd hd).symm
  simpa only [sharedShortDifferenceQuotient, mul_comm] using (Int.ediv_mul_cancel hh).symm

end

end Erdos287.PairPrimeMoment
