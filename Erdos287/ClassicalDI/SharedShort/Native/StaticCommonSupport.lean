import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonUnits
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonInverseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GateAlgebra
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedClassWeight

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase

set_option maxHeartbeats 30000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedFrozenCommon_gated_support (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (s d dL dR m n : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (hi : Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2)
    (hz : Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2)
    (hs : s.Coprime (actualSharedFixedModulus i z)) (hgap : m ≡ n [MOD s]) (t h : ℤ) :
    (if (d * m).Coprime (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi)) ∧
        (d * n).Coprime (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz)) then
      if longInverseResidue (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
          (Dispersion.actualDensityResidue (actualSharedDynamicRoot i hi)) (d * m) ≡
        longInverseResidue (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))
          (Dispersion.actualDensityResidue (actualSharedDynamicRoot z hz)) (d * n)
          [MOD Nat.gcd (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
            (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))] then
        actualSharedFrozenCommonExpression i z s dL dR m n t h else 0
      else 0) =
      if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
          actualSharedFixedBaseGate i z m n then
        actualSharedFrozenCommonExpression i z s dL dR m n t h else 0 := by
  have hs' : s.Coprime (actualSharedFixedModulus (actualSharedDynamicRoot i hi) (actualSharedDynamicRoot z hz)) := by
    simpa only [actualSharedFixedModulus_dynamic] using hs
  have he := finite_unit_compatibility_gate_reduce
    ((d * m).Coprime (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi)) ∧
      (d * n).Coprime (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz)))
    (d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
      m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z))
    (longInverseResidue (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
        (Dispersion.actualDensityResidue (actualSharedDynamicRoot i hi)) (d * m) ≡
      longInverseResidue (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))
        (Dispersion.actualDensityResidue (actualSharedDynamicRoot z hz)) (d * n)
        [MOD Nat.gcd (Dispersion.actualDensityModulus (actualSharedDynamicRoot i hi))
          (Dispersion.actualDensityModulus (actualSharedDynamicRoot z hz))])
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

def actualSharedExpandedClassPeriod (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) : ℕ :=
  actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR) * (actualSharedAuxPrimitive z i * dL)

theorem actualSharedExpandedClassPeriod_eq (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    actualSharedExpandedClassPeriod i z dL dR = (dL * dR) * actualSharedClassPeriod i z := by
  unfold actualSharedExpandedClassPeriod actualSharedClassPeriod
  ring

theorem actualSharedExpandedClassPeriod_base_dvd (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    (actualSharedBaseGates i z).period ∣ actualSharedExpandedClassPeriod i z dL dR := by
  rw [actualSharedExpandedClassPeriod_eq]
  exact (actualSharedBaseGates_period_dvd_classPeriod i z).trans (dvd_mul_left _ _)

end

end Erdos287.ClassicalDI.SharedShort.Native
