import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WeightPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualSquare

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot
  actualPairCarrierRootWeight actualDensityWeight actualSharedReciprocalExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedReciprocalGatedPhase (i z : ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z) then
      if hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
        longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
          [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)] then
        actualSharedReciprocalExpression i z m n hm (sharedShortDifferenceQuotient short m n) h
      else 0
    else 0
  else 0

theorem actualSharedWeightedPhase_eq_reciprocal (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : ActualDensityRoot A e N S T short, actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (i z : ActualDensityRoot A e N S T short) (m n : ℕ) (hm0 : 0 < m) (hmn : m.Coprime n) (h : ℤ) :
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      pairedCRTPhase (actualDensityModulus i) (actualDensityModulus z)
        (actualDensityResidue i) (actualDensityResidue z) m n h =
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      actualSharedReciprocalGatedPhase i z m n h := by
  by_cases hi : actualPairCarrierRootWeight P hN f i = 0
  · simp only [hi, zero_mul]
  by_cases hz : actualPairCarrierRootWeight P hN f z = 0
  · simp only [hz, star_zero, mul_zero, zero_mul]
  have hdi := actualSharedPairWeight_density_ne_zero P hN f i hi
  have hdz := actualSharedPairWeight_density_ne_zero P hN f z hz
  by_cases hu : m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z)
  · by_cases hc : longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
        longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
          [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]
    · have hsi := actualSharedWeight_composite_squarefree hN f i hdi
      have hsz := actualSharedWeight_composite_squarefree hN f z hdz
      have he := actualSharedPairedCRTPhase_eq_full_reciprocal i z m n hm0 hu.1 hu.2 hc hsi hsz
        (actualSharedShort_coprime_fixed i z (hf i hdi)) (sharedShortDifferenceQuotient short m n) h
        (actualSharedDifferenceQuotient_spec i z m n hu.1 hu.2 hc)
        (actualShared_cross_inverse_coprime i z m n hu.1 hu.2 hsz hmn)
        ((ZMod.isUnit_iff_coprime _ _).mpr (actualSharedLeft_coprime_fixed i z m hu.1))
      simp only [actualSharedReciprocalGatedPhase, dite_eq_left hm0, ite_eq_left hu, dite_eq_left hc]
      exact congrArg (fun w : ℂ ↦ actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) * w) he
    · simp only [pairedCRTPhase, ite_eq_left hu, dite_eq_right hc, actualSharedReciprocalGatedPhase,
        dite_eq_left hm0, ite_eq_left hu, dite_eq_right hc, mul_zero]
  · simp only [pairedCRTPhase, ite_eq_right hu, actualSharedReciprocalGatedPhase,
      dite_eq_left hm0, ite_eq_right hu, mul_zero]

end

end Erdos287.PairPrimeMoment
