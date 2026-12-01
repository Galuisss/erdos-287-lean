import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualScaledResidue
import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase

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

def actualSharedDilatedRoot (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) : ℕ :=
  A.primeSlopes (e (.inl 1)) *
    mergedRootResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
      (longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m)
      (longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n) hc

end

end Erdos287.ClassicalDI.SharedShort.Native
