import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonUnits
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonInverseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GateAlgebra
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedClassWeight

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

set_option maxHeartbeats 30000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedFrozenCommon_gated_support (i z : ActualDensityRoot A e N Aux WF 1)
    (s d dL dR m n : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (hi : actualPoissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : actualPoissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (hs : s.Coprime (actualSharedFixedModulus i z)) (hgap : m ≡ n [MOD s]) (t h : ℤ) :
    (if (d * m).Coprime (actualDensityModulus (actualSharedDynamicRoot i hi)) ∧
        (d * n).Coprime (actualDensityModulus (actualSharedDynamicRoot z hz)) then
      if longInverseResidue (actualDensityModulus (actualSharedDynamicRoot i hi))
          (actualDensityResidue (actualSharedDynamicRoot i hi)) (d * m) ≡
        longInverseResidue (actualDensityModulus (actualSharedDynamicRoot z hz))
          (actualDensityResidue (actualSharedDynamicRoot z hz)) (d * n)
          [MOD Nat.gcd (actualDensityModulus (actualSharedDynamicRoot i hi))
            (actualDensityModulus (actualSharedDynamicRoot z hz))] then
        actualSharedFrozenCommonExpression i z s dL dR m n t h else 0
      else 0) =
      if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
          actualSharedFixedBaseGate i z m n then
        actualSharedFrozenCommonExpression i z s dL dR m n t h else 0 := by
  have hs' : s.Coprime (actualSharedFixedModulus (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)) := by
    simpa only [actualSharedFixedModulus_dynamic] using hs
  have he := finite_unit_compatibility_gate_reduce
    ((d * m).Coprime (actualDensityModulus (actualSharedDynamicRoot i hi)) ∧
      (d * n).Coprime (actualDensityModulus (actualSharedDynamicRoot z hz)))
    (d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
      m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z))
    (longInverseResidue (actualDensityModulus (actualSharedDynamicRoot i hi))
        (actualDensityResidue (actualSharedDynamicRoot i hi)) (d * m) ≡
      longInverseResidue (actualDensityModulus (actualSharedDynamicRoot z hz))
        (actualDensityResidue (actualSharedDynamicRoot z hz)) (d * n)
        [MOD Nat.gcd (actualDensityModulus (actualSharedDynamicRoot i hi))
          (actualDensityModulus (actualSharedDynamicRoot z hz))])
    (actualSharedFixedBaseGate i z m n)
    (actualSharedFrozenCommonExpression i z s dL dR m n t h)
    (actualSharedFrozenCommon_own_unit_gate i z s d dL dR m n hi hz hgap t h)
    (fun hu ↦ (actualSharedCommonInverseCompatibility_base (actualSharedDynamicRoot i hi)
      (actualSharedDynamicRoot z hz) d m n hu.1 hu.2 hs' hgap).trans
      (actualSharedFixedBaseGate_dynamic i z s m n hi hz))
  have hg :
      ((d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
        m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z)) ∧
        actualSharedFixedBaseGate i z m n) ↔
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
        actualSharedFixedBaseGate i z m n := by
    constructor
    · rintro ⟨⟨hd, _, _⟩, hb⟩
      exact ⟨hd, hb⟩
    · rintro ⟨hd, hb⟩
      exact ⟨⟨hd, hb.1.1, hb.1.2⟩, hb⟩
  simpa only [hg] using he

def actualSharedExpandedClassPeriod (i z : ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) : ℕ :=
  actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR) * (actualSharedAuxPrimitive z i * dL)

theorem actualSharedExpandedClassPeriod_eq (i z : ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    actualSharedExpandedClassPeriod i z dL dR = (dL * dR) * actualSharedClassPeriod i z := by
  unfold actualSharedExpandedClassPeriod actualSharedClassPeriod
  ring

theorem actualSharedExpandedClassPeriod_base_dvd (i z : ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    (actualSharedBaseGates i z).period ∣ actualSharedExpandedClassPeriod i z dL dR := by
  rw [actualSharedExpandedClassPeriod_eq]
  exact (actualSharedBaseGates_period_dvd_classPeriod i z).trans (dvd_mul_left _ _)

end

end Erdos287.PairPrimeMoment
