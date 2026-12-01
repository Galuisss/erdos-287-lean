import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UnitGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullPhase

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
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedReciprocalExpression_nonzero_units (i z : ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m) (t h : ℤ) (hp : actualSharedReciprocalExpression i z m n hm t h ≠ 0) :
    m.Coprime (actualSharedPrimitive i z) ∧ n.Coprime (actualSharedPrimitive z i) ∧ m.Coprime n := by
  unfold actualSharedReciprocalExpression at hp
  have hh := @sharedWF_full_nonzero_units (actualSharedFixedModulus i z)
    (actualSharedAuxPrimitive i z) (actualSharedAuxPrimitive z i)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) short m n
    ⟨(actualSharedFixedModulus_pos i z).ne'⟩ ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
    ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩ ⟨(actualSharedLongPrimitive_pos z i).ne'⟩ ⟨hm.ne'⟩
    (actualSharedIntegerMain A e) (actualSharedIntegerAux i) (actualSharedIntegerAux z)
    (actualSharedIntegerBase i z m) t h hp
  simpa only [actualSharedPrimitive_factor] using hh

theorem actualSharedModulus_eq_base_primitive (i z : ActualDensityRoot A e N S T short) :
    actualDensityModulus i = actualSharedBaseModulus i z * actualSharedPrimitive i z * short := by
  have hfactor : actualSharedOverlap i z * actualSharedPrimitive i z = actualSharedComposite i :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left (actualSharedComposite i) (actualSharedComposite z))
  have hQ : actualDensityModulus i = zeroModeFixedModulus A (e (.inl 0)) * actualSharedComposite i * short := by
    simp only [actualDensityModulus, zeroModeFixedModulus, actualSharedComposite, mul_assoc]
  rw [hQ, ← hfactor]
  unfold actualSharedBaseModulus
  ring

theorem actualSharedReciprocal_own_unit_gate (i z : ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m) (t h : ℤ) (hgap : m ≡ n [MOD short]) :
    (if m.Coprime (actualDensityModulus i) ∧ n.Coprime (actualDensityModulus z) then
      actualSharedReciprocalExpression i z m n hm t h else 0) =
    if m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z) then
      actualSharedReciprocalExpression i z m n hm t h else 0 := by
  rw [actualSharedModulus_eq_base_primitive i z, actualSharedModulus_eq_base_primitive z i,
    ← actualSharedBaseModulus_symm i z]
  exact sharedWF_own_unit_gate_reduce (actualSharedBaseModulus i z)
    (actualSharedPrimitive i z) (actualSharedPrimitive z i) short m n hgap _
    (actualSharedReciprocalExpression_nonzero_units i z m n hm t h)

end

end Erdos287.PairPrimeMoment
