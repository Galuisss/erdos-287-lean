import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualReduced
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalBase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedReducedCoefficient actualSharedDilatedRoot reciprocalBaseCoordinate

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedFrozenBaseRoot (i z : ActualDensityRoot A e N S T short) (m : ℕ) :
    ZMod (actualSharedFixedModulus i z) := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  exact reciprocalBaseCoordinate (actualSharedFixedModulus i z) (A.primeSlopes (e (.inl 1)))
    (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) m

theorem actualSharedDilatedRoot_cast_base (i z : ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (actualDensityModulus i))
    (hu : IsUnit (m : ZMod (actualSharedFixedModulus i z)))
    (hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
      longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
        [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) :
    (actualSharedDilatedRoot i z m n hc : ZMod (actualSharedFixedModulus i z)) =
      actualSharedFrozenBaseRoot i z m := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  have hr := ((actualSharedResidue_reduce_main i i.1.val.2 (dvd_refl _)).mul_left'
    (A.primeSlopes (e (.inl 1)))).of_dvd (actualSharedFixedModulus_dvd_reduced_left i z)
  have he := ((actualSharedDilatedRoot_left i z m n hm hc).of_dvd
    (actualSharedFixedModulus_dvd_left i z)).trans hr
  exact reciprocalBaseCoordinate_of_modEq (actualSharedFixedModulus i z) (actualSharedDilatedRoot i z m n hc)
    (A.primeSlopes (e (.inl 1))) (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) m he hu

end

end Erdos287.PairPrimeMoment
