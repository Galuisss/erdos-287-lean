import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootData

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

theorem actualSharedDilatedRoot_left (i z : ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (actualDensityModulus i))
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) :
    actualSharedDilatedRoot i z m n hc * m ≡
      A.primeSlopes (e (.inl 1)) * actualDensityResidue i
        [MOD A.primeSlopes (e (.inl 1)) * actualDensityModulus i] := by
  have he := ((mergedRootResidue_spec (actualDensityModulus i) (actualDensityModulus z) _ _ hc).1.mul_right m).trans
    (longInverseResidue_spec _ _ _ (actualDensityResidue_coprime i) hm)
  simpa only [actualSharedDilatedRoot, Nat.mul_assoc] using he.mul_left' (A.primeSlopes (e (.inl 1)))

end

end Erdos287.PairPrimeMoment
