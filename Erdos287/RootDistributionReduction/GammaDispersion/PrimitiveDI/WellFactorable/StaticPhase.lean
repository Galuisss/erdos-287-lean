import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticParameters

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

def actualSharedStaticPeriod (i z : ActualDensityRoot A e N S T 1) (short : ℕ) : ℕ :=
  actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * short

def actualSharedStaticExpression (i z : ActualDensityRoot A e N S T 1) (short m n : ℕ)
    (hm : 0 < m) (t h : ℤ) : ℂ := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  exact sharedWFFullExpression (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short m n
    (actualSharedIntegerMain A e) (actualSharedIntegerAux i) (actualSharedIntegerAux z)
    (actualSharedIntegerBase i z m) t h

theorem actualSharedPair_period_dynamic (i z : ActualDensityRoot A e N S T 1) (short : ℕ)
    (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2) :
    Nat.lcm (actualDensityModulus (actualSharedDynamicRoot i hi)) (actualDensityModulus (actualSharedDynamicRoot z hz)) =
      actualSharedStaticPeriod i z short := by
  rw [actualSharedPair_period]
  simp only [actualSharedOverlap_dynamic, actualSharedPrimitive_dynamic]
  unfold actualSharedStaticPeriod actualSharedBaseModulus
  ring

theorem actualSharedReciprocalExpression_dynamic (i z : ActualDensityRoot A e N S T 1) (short m n : ℕ)
    (hi : actualPoissonLabelGood A e N short i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N short z.1.val.1 z.1.val.2) (hm : 0 < m) (t h : ℤ) :
    actualSharedReciprocalExpression (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz) m n hm t h =
      actualSharedStaticExpression i z short m n hm t h := by
  unfold actualSharedReciprocalExpression actualSharedStaticExpression
  simp only [actualSharedFixedModulus_dynamic, actualSharedAuxPrimitive_dynamic,
    actualSharedLongPrimitive_dynamic, actualSharedIntegerAux_dynamic, actualSharedIntegerBase_dynamic]

end

end Erdos287.PairPrimeMoment
