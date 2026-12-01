import Erdos287.RootDistributionReduction.PrefixZeroMode.CanonicalUnitPhase
import Erdos287.RootDistributionReduction.UnitAuxiliarySlice.DensityData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

set_option maxHeartbeats 10000

theorem actualSharedScaledResidue_main (i : ActualDensityRoot A e N S T short)
    (d : ℕ) (hd : d ∣ i.1.val.2 * short) :
    ((A.primeSlopes (e (.inl 1)) * actualDensityResidue i : ℕ) : ZMod d) =
      (A.primeSlopes (e (.inl 1)) : ZMod d) - A.primeSlopes (e (.inl 0)) := by
  have hi := actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨hi.2.2.2.1.ne'⟩
  simpa only [Nat.cast_mul, actualDensityResidue] using
    canonicalPrimeResidue_mul_slope_of_dvd A (preSieveCutoff sieveDimension) e
    i.1.val.1 (i.1.val.2 * short) i.2.val d hi.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2 hd

end

end Erdos287.PairPrimeMoment
