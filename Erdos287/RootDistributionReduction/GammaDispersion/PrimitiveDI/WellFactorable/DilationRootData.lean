import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualScaledResidue
import Erdos287.RootDistributionReduction.GammaDispersion.SquarePhase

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

def actualSharedDilatedRoot (i z : ActualDensityRoot A e N S T short) (m n : ℕ)
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) : ℕ :=
  A.primeSlopes (e (.inl 1)) *
    mergedRootResidue (actualDensityModulus i) (actualDensityModulus z)
      (longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m)
      (longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n) hc

end

end Erdos287.PairPrimeMoment
