import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualUnitGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GateAlgebra

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot actualSharedReciprocalExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedFixedBaseGate (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ) : Prop :=
  (m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z)) ∧
    longInverseResidue (actualSharedBaseGates i z).leftModulus (actualSharedBaseGates i z).leftCoefficient m ≡
      longInverseResidue (actualSharedBaseGates i z).rightModulus (actualSharedBaseGates i z).rightCoefficient n
        [MOD actualSharedBaseModulus i z]

def actualSharedBaseGatedPhase (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m ≡ n [MOD short] then
      if actualSharedFixedBaseGate i z m n then
        actualSharedReciprocalExpression i z m n hm (sharedShortDifferenceQuotient short m n) h
      else 0
    else 0
  else 0

theorem actualSharedReciprocalGatedPhase_eq_base (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (h : ℤ) (hs : short.Coprime (actualSharedFixedModulus i z)) :
    actualSharedReciprocalGatedPhase i z m n h = actualSharedBaseGatedPhase i z m n h := by
  by_cases hm : 0 < m
  · by_cases hgap : m ≡ n [MOD short]
    · simp only [actualSharedReciprocalGatedPhase, actualSharedBaseGatedPhase, dite_eq_left hm, ite_eq_left hgap]
      have he := finite_unit_compatibility_gate_reduce
          (m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z))
          (m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z))
          (longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
            longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
              [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)])
          (longInverseResidue (actualSharedBaseGates i z).leftModulus (actualSharedBaseGates i z).leftCoefficient m ≡
            longInverseResidue (actualSharedBaseGates i z).rightModulus (actualSharedBaseGates i z).rightCoefficient n
              [MOD actualSharedBaseModulus i z])
          (actualSharedReciprocalExpression i z m n hm (sharedShortDifferenceQuotient short m n) h)
          (actualSharedReciprocal_own_unit_gate i z m n hm (sharedShortDifferenceQuotient short m n) h hgap)
          (fun hu ↦ actualSharedInverseCompatibility_base i z m n hu.1 hu.2 hs hgap)
      apply he.trans
      by_cases hg : actualSharedFixedBaseGate i z m n
      · have hg' := hg
        unfold actualSharedFixedBaseGate at hg'
        simp only [ite_eq_left hg, ite_eq_left hg']
      · have hg' := hg
        unfold actualSharedFixedBaseGate at hg'
        simp only [ite_eq_right hg, ite_eq_right hg']
    · have hcompat : ∀ hu : m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z),
          ¬(longInverseResidue (Dispersion.actualDensityModulus i) (Dispersion.actualDensityResidue i) m ≡
            longInverseResidue (Dispersion.actualDensityModulus z) (Dispersion.actualDensityResidue z) n
              [MOD Nat.gcd (Dispersion.actualDensityModulus i) (Dispersion.actualDensityModulus z)]) := by
        intro hu hc
        have hh := actualInverseCompatibility_implies_wf_modEq i z m n hu.1 hu.2 hc
        exact hgap (hh.of_dvd (Nat.dvd_gcd (dvd_mul_left short i.1.val.2) (dvd_mul_left short z.1.val.2)))
      simp only [actualSharedReciprocalGatedPhase, actualSharedBaseGatedPhase, dite_eq_left hm, ite_eq_right hgap]
      split_ifs with hu hc
      · exact (hcompat hu hc).elim
      all_goals rfl
  · simp only [actualSharedReciprocalGatedPhase, actualSharedBaseGatedPhase, dite_eq_right hm]

theorem actualSharedFixedBaseGate_eq (i z : Dispersion.ActualDensityRoot A e N S T short) (m n : ℕ) :
    actualSharedFixedBaseGate i z m n ↔ (actualSharedBaseGates i z).gate m n := by
  change ((m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z)) ∧ _) ↔
    (m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z) ∧
      longInverseResidue (actualSharedBaseGates i z).leftModulus (actualSharedBaseGates i z).leftCoefficient m ≡
        longInverseResidue (actualSharedBaseGates i z).rightModulus (actualSharedBaseGates i z).rightCoefficient n
          [MOD Nat.gcd (actualSharedBaseModulus i z) (actualSharedBaseModulus i z)])
  rw [Nat.gcd_self]
  tauto

end

end Erdos287.ClassicalDI.SharedShort.Native
