import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticRoots
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCoprime

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem aux_dvd_overlap_primitive (a g : ℕ) : a ∣ g * (a / Nat.gcd g a) := by
  have hh := Nat.mul_dvd_mul_right (Nat.gcd_dvd_left g a) (a / Nat.gcd g a)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right g a)] at hh

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ}

def actualSharedClassPeriod (i z : Dispersion.ActualDensityRoot A e N S T 1) : ℕ :=
  actualSharedFixedModulus i z * actualSharedAuxPrimitive i z * actualSharedAuxPrimitive z i

theorem actualSharedClassPeriod_pos (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    0 < actualSharedClassPeriod i z :=
  Nat.mul_pos (Nat.mul_pos (actualSharedFixedModulus_pos i z) (actualSharedAuxPrimitive_pos i z))
    (actualSharedAuxPrimitive_pos z i)

theorem actualSharedClassPeriod_fixed_dvd (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    actualSharedFixedModulus i z ∣ actualSharedClassPeriod i z :=
  (dvd_mul_right _ _).trans (dvd_mul_right _ _)

theorem actualSharedClassPeriod_aux_left_dvd (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    i.1.val.1 ∣ actualSharedClassPeriod i z := by
  have ha := aux_dvd_overlap_primitive i.1.val.1 (actualSharedOverlap i z)
  have hg : actualSharedOverlap i z ∣ actualSharedFixedModulus i z := dvd_mul_left _ _
  exact ha.trans ((Nat.mul_dvd_mul_right hg (actualSharedAuxPrimitive i z)).trans (dvd_mul_right _ _))

theorem actualSharedClassPeriod_symm (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    actualSharedClassPeriod i z = actualSharedClassPeriod z i := by
  unfold actualSharedClassPeriod actualSharedFixedModulus actualSharedOverlap
  rw [Nat.gcd_comm (actualSharedComposite z) (actualSharedComposite i)]
  ring

theorem actualSharedClassPeriod_slope_dvd (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    A.primeSlopes (e (.inl 1)) ∣ actualSharedClassPeriod i z := by
  apply dvd_trans _ (actualSharedClassPeriod_fixed_dvd i z)
  exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)

theorem actualSharedClassPeriod_presieve_dvd (i z : Dispersion.ActualDensityRoot A e N S T 1) :
    preSieveModulus (SieveModel.preCutoff) A.modulus ∣ actualSharedClassPeriod i z := by
  apply dvd_trans _ (actualSharedClassPeriod_fixed_dvd i z)
  have hF : Dispersion.zeroModeFixedModulus A (e (.inl 0)) ∣ actualSharedFixedModulus i z :=
    (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  exact (dvd_mul_left _ _).trans hF

theorem actualPoissonLabelGood_static_short (i : Dispersion.ActualDensityRoot A e N S T 1) (short : ℕ) :
    Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 ↔
      0 < short ∧ short.Coprime (preSieveModulus (SieveModel.preCutoff) A.modulus * i.1.val.1) ∧
        (A.primeSlopes (e (.inl 1))).Coprime short := by
  constructor
  · intro h
    exact ⟨Nat.pos_of_mul_pos_left h.2.2.2.1,
      h.2.2.2.2.1.of_dvd_left (dvd_mul_left short i.1.val.2),
      h.2.2.2.2.2.of_dvd_right (dvd_mul_left short i.1.val.2)⟩
  · rintro ⟨hs, hW, hA⟩
    have hi := Dispersion.actualDensityLabel_good i.1
    have hr : 0 < i.1.val.2 := by simpa only [mul_one] using hi.2.2.2.1
    have hrW : i.1.val.2.Coprime (preSieveModulus (SieveModel.preCutoff) A.modulus * i.1.val.1) := by
      simpa only [mul_one, SieveModel.modulus] using hi.2.2.2.2.1
    have hAr : (A.primeSlopes (e (.inl 1))).Coprime i.1.val.2 := by
      simpa only [mul_one] using hi.2.2.2.2.2
    exact ⟨hi.1, hi.2.1, hi.2.2.1, Nat.mul_pos hr hs, hrW.mul_left hW, hAr.mul_right hA⟩

theorem actualSharedStaticSupport_iff (i z : Dispersion.ActualDensityRoot A e N S T 1) (short : ℕ) :
    (Dispersion.poissonLabelGood A e N short i.1.val.1 i.1.val.2 ∧
      Dispersion.poissonLabelGood A e N short z.1.val.1 z.1.val.2 ∧ short.Coprime (actualSharedFixedModulus i z)) ↔
    0 < short ∧ short.Coprime (actualSharedClassPeriod i z) := by
  rw [actualPoissonLabelGood_static_short i, actualPoissonLabelGood_static_short z]
  constructor
  · rintro ⟨⟨hs, hi, hAi⟩, ⟨_, hz, hAz⟩, hΔ⟩
    exact ⟨hs, (hΔ.mul_right ((hi.of_dvd_right (dvd_mul_left i.1.val.1 _)).of_dvd_right
      (actualSharedAuxPrimitive_dvd i z))).mul_right
        ((hz.of_dvd_right (dvd_mul_left z.1.val.1 _)).of_dvd_right (actualSharedAuxPrimitive_dvd z i))⟩
  · rintro ⟨hs, hD⟩
    have hW := hD.of_dvd_right (actualSharedClassPeriod_presieve_dvd i z)
    have hi := hD.of_dvd_right (actualSharedClassPeriod_aux_left_dvd i z)
    have hz : short.Coprime z.1.val.1 := hD.of_dvd_right
      (by rw [actualSharedClassPeriod_symm i z]; exact actualSharedClassPeriod_aux_left_dvd z i)
    have hA := (hD.of_dvd_right (actualSharedClassPeriod_slope_dvd i z)).symm
    exact ⟨⟨hs, hW.mul_right hi, hA⟩, ⟨hs, hW.mul_right hz, hA⟩,
      hD.of_dvd_right (actualSharedClassPeriod_fixed_dvd i z)⟩

end

end Erdos287.ClassicalDI.SharedShort.Native
