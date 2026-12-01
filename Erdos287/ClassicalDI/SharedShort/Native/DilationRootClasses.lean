import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootData

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open Finset PairPrimeMoment SinglePrimeMoment BFMCoefficients
open scoped Classical

set_option maxHeartbeats 20000

attribute [local instance] lcmNeZero

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedDilatedRoot_left (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    actualSharedDilatedRoot i z m n hc * m ≡
      A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityResidue i
        [MOD A.primeSlopes (e (.inl 1)) * Dispersion.actualDensityModulus i] := by
  have he := ((mergedRootResidue_spec (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z) _ _ hc).1.mul_right m).trans
    (longInverseResidue_spec _ _ _ (Dispersion.actualDensityResidue_coprime i) hm)
  simpa only [actualSharedDilatedRoot, Nat.mul_assoc] using he.mul_left' (A.primeSlopes (e (.inl 1)))

end

end Erdos287.ClassicalDI.SharedShort.Native
