import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationChar
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootClasses

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

set_option maxHeartbeats 20000

attribute [local instance] lcmNeZero

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedRootAddChar (i z : ActualDensityRoot A e N S T short) (m n : ℕ)
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) (h : ℤ) : ℂ :=
  @dilatedCRTAddChar (A.primeSlopes (e (.inl 1)))
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
      m n ⟨(A.primeSlopes_pos _).ne'⟩ (actualDensityModulus_neZero i) (actualDensityModulus_neZero z) hc h

theorem actualSharedRootPhase_dilation (i z : ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (actualDensityModulus i)) (hn : n.Coprime (actualDensityModulus z))
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) (h : ℤ) :
    pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
      (actualDensityResidue i) (actualDensityResidue z) m n h = actualSharedRootAddChar i z m n hc h := by
  exact @pairedCRTPhase_eq_dilatedChar (A.primeSlopes (e (.inl 1)))
    (actualDensityModulus i) (actualDensityModulus z) (actualDensityResidue i) (actualDensityResidue z)
      m n ⟨(A.primeSlopes_pos _).ne'⟩ (actualDensityModulus_neZero i) (actualDensityModulus_neZero z) hm hn hc h

end

end Erdos287.PairPrimeMoment
