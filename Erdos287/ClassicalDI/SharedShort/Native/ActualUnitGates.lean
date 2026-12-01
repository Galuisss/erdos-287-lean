import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.UnitGates
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseCompatibility
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullPhase

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedDilatedRoot
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerRoot

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedReciprocalExpression_nonzero_units (i z : Dispersion.ActualDensityRoot A e N S T short)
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

theorem actualSharedModulus_eq_base_primitive (i z : Dispersion.ActualDensityRoot A e N S T short) :
    Dispersion.actualDensityModulus i = actualSharedBaseModulus i z * actualSharedPrimitive i z * short := by
  have hfactor : actualSharedOverlap i z * actualSharedPrimitive i z = actualSharedComposite i :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left (actualSharedComposite i) (actualSharedComposite z))
  have hQ : Dispersion.actualDensityModulus i = Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedComposite i * short := by
    simp only [Dispersion.actualDensityModulus, Dispersion.zeroModeFixedModulus, SieveModel.modulus, actualSharedComposite, mul_assoc]
  rw [hQ, ← hfactor]
  unfold actualSharedBaseModulus
  ring

theorem actualSharedReciprocal_own_unit_gate (i z : Dispersion.ActualDensityRoot A e N S T short)
    (m n : ℕ) (hm : 0 < m) (t h : ℤ) (hgap : m ≡ n [MOD short]) :
    (if m.Coprime (Dispersion.actualDensityModulus i) ∧ n.Coprime (Dispersion.actualDensityModulus z) then
      actualSharedReciprocalExpression i z m n hm t h else 0) =
    if m.Coprime (actualSharedBaseModulus i z) ∧ n.Coprime (actualSharedBaseModulus i z) then
      actualSharedReciprocalExpression i z m n hm t h else 0 := by
  rw [actualSharedModulus_eq_base_primitive i z, actualSharedModulus_eq_base_primitive z i,
    ← actualSharedBaseModulus_symm i z]
  exact sharedWF_own_unit_gate_reduce (actualSharedBaseModulus i z)
    (actualSharedPrimitive i z) (actualSharedPrimitive z i) short m n hgap _
    (actualSharedReciprocalExpression_nonzero_units i z m n hm t h)

end

end Erdos287.ClassicalDI.SharedShort.Native
