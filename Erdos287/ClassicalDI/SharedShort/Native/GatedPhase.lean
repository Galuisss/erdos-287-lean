import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WeightPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualSquare

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot
  SharedShort.actualPairCarrierRootWeight Dispersion.actualDensityWeight actualSharedReciprocalExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedReciprocalGatedPhase (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z) then
      if hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
        longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
          [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)] then
        actualSharedReciprocalExpression i z m n hm (sharedShortDifferenceQuotient short m n) h
      else 0
    else 0
  else 0

theorem actualSharedWeightedPhase_eq_reciprocal (P : Finset (ℕ × ℕ))
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : Dispersion.ActualDensityRoot A e N S T short, Dispersion.actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ) (hm0 : 0 < m) (hmn : m.Coprime n) (h : ℤ) :
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      pairedCRTPhase (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)
        (Dispersion.actualDensityResidue i) (Dispersion.actualDensityResidue z) m n h =
    SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) *
      actualSharedReciprocalGatedPhase i z m n h := by
  by_cases hi : SharedShort.actualPairCarrierRootWeight P hN f i = 0
  · simp only [hi, zero_mul]
  by_cases hz : SharedShort.actualPairCarrierRootWeight P hN f z = 0
  · simp only [hz, star_zero, mul_zero, zero_mul]
  have hdi := actualSharedPairWeight_density_ne_zero P hN f i hi
  have hdz := actualSharedPairWeight_density_ne_zero P hN f z hz
  by_cases hu : m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z)
  · by_cases hc : longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
        longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
          [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]
    · have hsi := actualSharedWeight_composite_squarefree hN f i hdi
      have hsz := actualSharedWeight_composite_squarefree hN f z hdz
      have he := actualSharedPairedCRTPhase_eq_full_reciprocal i z m n hm0 hu.1 hu.2 hc hsi hsz
        (actualSharedShort_coprime_fixed i z (hf i hdi)) (sharedShortDifferenceQuotient short m n) h
        (actualSharedDifferenceQuotient_spec i z m n hu.1 hu.2 hc)
        (actualShared_cross_inverse_coprime i z m n hu.1 hu.2 hsz hmn)
        ((ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hu.1))
      simp only [actualSharedReciprocalGatedPhase, dite_eq_left hm0, ite_eq_left hu, dite_eq_left hc]
      exact congrArg (fun w : ℂ ↦ SharedShort.actualPairCarrierRootWeight P hN f i * star (SharedShort.actualPairCarrierRootWeight P hN f z) * w) he
    · simp only [pairedCRTPhase, ite_eq_left hu, dite_eq_right hc, actualSharedReciprocalGatedPhase,
        dite_eq_left hm0, ite_eq_left hu, dite_eq_right hc, mul_zero]
  · simp only [pairedCRTPhase, ite_eq_right hu, actualSharedReciprocalGatedPhase,
      dite_eq_left hm0, ite_eq_right hu, mul_zero]

end

end Erdos287.ClassicalDI.SharedShort.Native
