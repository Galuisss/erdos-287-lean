import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualReduced
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ReciprocalBase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedReducedCoefficient actualSharedDilatedRoot reciprocalBaseCoordinate

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedFrozenBaseRoot (i z : Dispersion.ActualDensityRoot A e N S T short) (m : ℕ) :
    ZMod (actualSharedFixedModulus i z) := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  exact reciprocalBaseCoordinate (actualSharedFixedModulus i z) (A.primeSlopes (e (.inl 1)))
    (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) m

theorem actualSharedDilatedRoot_cast_base (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i))
    (hu : IsUnit (m : ZMod (actualSharedFixedModulus i z)))
    (hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
      longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
        [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) :
    (actualSharedDilatedRoot i z m n hc : ZMod (actualSharedFixedModulus i z)) =
      actualSharedFrozenBaseRoot i z m := by
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  have hr := ((actualSharedResidue_reduce_main i i.1.val.2 (dvd_refl _)).mul_left'
    (A.primeSlopes (e (.inl 1)))).of_dvd (actualSharedFixedModulus_dvd_reduced_left i z)
  have he := ((actualSharedDilatedRoot_left i z m n hm hc).of_dvd
    (actualSharedFixedModulus_dvd_left i z)).trans hr
  exact reciprocalBaseCoordinate_of_modEq (actualSharedFixedModulus i z) (actualSharedDilatedRoot i z m n hc)
    (A.primeSlopes (e (.inl 1))) (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) m he hu

end

end Erdos287.ClassicalDI.SharedShort.Native
