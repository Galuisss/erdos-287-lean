import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseGatedPhase

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot actualSharedReciprocalExpression
  actualPairCarrierRootWeight actualDensityWeight

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedWeightedGate_eq_base (P : Finset (ℕ × ℕ))
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ i : ActualDensityRoot A e N S T short, actualDensityWeight hN f i ≠ 0 → i.1.val.2.Coprime short)
    (i z : ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) :
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      actualSharedReciprocalGatedPhase i z m n h =
    actualPairCarrierRootWeight P hN f i * star (actualPairCarrierRootWeight P hN f z) *
      actualSharedBaseGatedPhase i z m n h := by
  by_cases hi : actualPairCarrierRootWeight P hN f i = 0
  · simp only [hi, zero_mul]
  by_cases hz : actualPairCarrierRootWeight P hN f z = 0
  · simp only [hz, star_zero, mul_zero, zero_mul]
  have hdi := actualSharedPairWeight_density_ne_zero P hN f i hi
  rw [actualSharedReciprocalGatedPhase_eq_base i z m n h
    (actualSharedShort_coprime_fixed i z (hf i hdi))]

end

end Erdos287.PairPrimeMoment
