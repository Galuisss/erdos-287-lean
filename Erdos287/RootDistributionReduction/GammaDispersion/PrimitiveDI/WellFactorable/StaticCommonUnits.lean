import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorUnitGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualUnitGates

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedFrozenCommonExpression

set_option maxHeartbeats 30000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedFrozenCommon_nonzero_units (i z : ActualDensityRoot A e N Aux WF 1)
    (s dL dR m n : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (t h : ℤ)
    (hp : actualSharedFrozenCommonExpression i z s dL dR m n t h ≠ 0) :
    m.Coprime (actualSharedPrimitive i z) ∧ n.Coprime (actualSharedPrimitive z i) ∧ m.Coprime n := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedFrozenCommonExpression at hp
  have he := sharedWF_common_full_nonzero_units (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) s dL dR m n
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) t h hp
  simpa only [actualSharedPrimitive_factor] using he

theorem actualSharedFrozenCommon_own_unit_gate (i z : ActualDensityRoot A e N Aux WF 1)
    (s d dL dR m n : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (hgap : m ≡ n [MOD s]) (t h : ℤ) :
    (if (d * m).Coprime (actualDensityModulus (actualSharedDynamicRoot i hi)) ∧
        (d * n).Coprime (actualDensityModulus (actualSharedDynamicRoot z hz)) then
      actualSharedFrozenCommonExpression i z s dL dR m n t h else 0) =
      if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
          m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z) then
        actualSharedFrozenCommonExpression i z s dL dR m n t h else 0 := by
  have hiQ := actualSharedModulus_eq_base_primitive (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)
  have hzQ := actualSharedModulus_eq_base_primitive (actualSharedDynamicRoot z hz) (actualSharedDynamicRoot i hi)
  simp only [actualSharedBaseModulus_dynamic, actualSharedPrimitive_dynamic] at hiQ hzQ
  rw [← actualSharedBaseModulus_symm i z] at hzQ
  simp only [hiQ, hzQ]
  exact sharedWF_common_own_unit_gate_reduce (actualSharedBaseModulus i z)
    (actualSharedPrimitive i z) (actualSharedPrimitive z i) s d m n hgap _
    (actualSharedFrozenCommon_nonzero_units i z s dL dR m n t h)

end

end Erdos287.PairPrimeMoment
