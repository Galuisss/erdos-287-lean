import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualUnitGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GateAlgebra

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot actualSharedReciprocalExpression

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

def actualSharedFixedBaseGate (i z : ActualDensityRoot A e N S T short) (m n : ℕ) : Prop :=
  (m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z)) ∧
    longInverseResidue (actualSharedBaseGates i z).leftModulus (actualSharedBaseGates i z).leftCoefficient m ≡
      longInverseResidue (actualSharedBaseGates i z).rightModulus (actualSharedBaseGates i z).rightCoefficient n
        [MOD actualSharedBaseModulus i z]

def actualSharedBaseGatedPhase (i z : ActualDensityRoot A e N S T short) (m n : ℕ) (h : ℤ) : ℂ :=
  if hm : 0 < m then
    if m ≡ n [MOD short] then
      if actualSharedFixedBaseGate i z m n then
        actualSharedReciprocalExpression i z m n hm (sharedShortDifferenceQuotient short m n) h
      else 0
    else 0
  else 0

theorem actualSharedReciprocalGatedPhase_eq_base (i z : ActualDensityRoot A e N S T short)
    (m n : ℕ) (h : ℤ) (hs : short.Coprime (actualSharedFixedModulus i z)) :
    actualSharedReciprocalGatedPhase i z m n h = actualSharedBaseGatedPhase i z m n h := by
  by_cases hm : 0 < m
  · by_cases hgap : m ≡ n [MOD short]
    · simp only [actualSharedReciprocalGatedPhase, actualSharedBaseGatedPhase, dite_eq_left hm, ite_eq_left hgap]
      have he := finite_unit_compatibility_gate_reduce
          (m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z))
          (m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z))
          (longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
            longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
              [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)])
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
    · have hcompat : ∀ hu : m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z),
          ¬(longInverseResidue (actualDensityModulus i) (actualDensityResidue i) m ≡
            longInverseResidue (actualDensityModulus z) (actualDensityResidue z) n
              [MOD Nat.gcd (actualDensityModulus i) (actualDensityModulus z)]) := by
        intro hu hc
        have hh := actualInverseCompatibility_implies_wf_modEq i z m n hu.1 hu.2 hc
        exact hgap (hh.of_dvd (Nat.dvd_gcd (dvd_mul_left short i.1.val.2) (dvd_mul_left short z.1.val.2)))
      simp only [actualSharedReciprocalGatedPhase, actualSharedBaseGatedPhase, dite_eq_left hm, ite_eq_right hgap]
      split_ifs with hu hc
      · exact (hcompat hu hc).elim
      all_goals rfl
  · simp only [actualSharedReciprocalGatedPhase, actualSharedBaseGatedPhase, dite_eq_right hm]

theorem actualSharedFixedBaseGate_eq (i z : ActualDensityRoot A e N S T short) (m n : ℕ) :
    actualSharedFixedBaseGate i z m n ↔ (actualSharedBaseGates i z).gate m n := by
  change ((m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z)) ∧ _) ↔
    (m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z) ∧
      longInverseResidue (actualSharedBaseGates i z).leftModulus (actualSharedBaseGates i z).leftCoefficient m ≡
        longInverseResidue (actualSharedBaseGates i z).rightModulus (actualSharedBaseGates i z).rightCoefficient n
          [MOD Nat.gcd (actualSharedBaseModulus i z) (actualSharedBaseModulus i z)])
  rw [Nat.gcd_self]
  tauto

end

end Erdos287.PairPrimeMoment
