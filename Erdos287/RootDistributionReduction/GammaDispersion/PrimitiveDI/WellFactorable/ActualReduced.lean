import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.WFSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.DilationRootAux

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {S T : Finset ℕ} {short : ℕ}

theorem actualSharedMain_coprime_fixed_aux (i : ActualDensityRoot A e N S T short) :
    i.1.val.2.Coprime (zeroModeFixedModulus A (e (.inl 0)) * i.1.val.1) := by
  have hd : i.1.val.2 ∣ actualSharedComposite i := dvd_mul_left _ _
  have hF := ((actualSharedComposite_coprime_fixed i).of_dvd_left hd).of_dvd_right
    (dvd_mul_left (zeroModeFixedModulus A (e (.inl 0))) (A.primeSlopes (e (.inl 1))))
  have ha := ((actualDensityLabel_good i.1).2.2.2.2.1.of_dvd_left (dvd_mul_right i.1.val.2 short)).of_dvd_right
    (dvd_mul_left i.1.val.1 (preSieveModulus (preSieveCutoff sieveDimension) A.modulus))
  exact hF.mul_right ha

theorem actualSharedAux_coprime_fixed (i : ActualDensityRoot A e N S T short) :
    i.1.val.1.Coprime (zeroModeFixedModulus A (e (.inl 0))) :=
  ((actualSharedComposite_coprime_fixed i).of_dvd_left (dvd_mul_right i.1.val.1 i.1.val.2)).of_dvd_right
    (dvd_mul_left (zeroModeFixedModulus A (e (.inl 0))) (A.primeSlopes (e (.inl 1))))

theorem actualSharedResidue_fixed (i : ActualDensityRoot A e N S T short) :
    actualDensityResidue i ≡ 1 [MOD zeroModeFixedModulus A (e (.inl 0))] := by
  have hi := actualDensityLabel_good i.1
  letI : NeZero (i.1.val.2 * short) := ⟨hi.2.2.2.1.ne'⟩
  simpa only [actualDensityResidue, zeroModeFixedModulus] using canonicalPrimeResidue_mod_fixed A (preSieveCutoff sieveDimension) e
    i.1.val.1 (i.1.val.2 * short) i.2.val hi.2.1 hi.2.2.2.2.1

def actualSharedReducedCoefficient (i : ActualDensityRoot A e N S T short) (d : ℕ) [NeZero d]
    (hd : d ∣ i.1.val.2) : ℕ :=
  canonicalPrimeResidue A (preSieveCutoff sieveDimension) e i.1.val.1 d i.2.val
    (actualDensityLabel_good i.1).2.1
    ((actualDensityLabel_good i.1).2.2.2.2.1.of_dvd_left (hd.trans (dvd_mul_right i.1.val.2 short)))

theorem actualSharedResidue_reduce_main (i : ActualDensityRoot A e N S T short) (d : ℕ) [NeZero d]
    (hd : d ∣ i.1.val.2) :
    actualDensityResidue i ≡ actualSharedReducedCoefficient i d hd
      [MOD zeroModeFixedModulus A (e (.inl 0)) * i.1.val.1 * d] := by
  have hi := actualDensityLabel_good i.1
  have hd' : d ∣ i.1.val.2 * short := hd.trans (dvd_mul_right i.1.val.2 short)
  have hmain := hi.2.2.2.2.1.of_dvd_left hd'
  have hredF : canonicalPrimeResidue A (preSieveCutoff sieveDimension) e i.1.val.1 d i.2.val hi.2.1 hmain ≡
      1 [MOD zeroModeFixedModulus A (e (.inl 0))] := by
    simpa only [zeroModeFixedModulus] using
      canonicalPrimeResidue_mod_fixed A (preSieveCutoff sieveDimension) e i.1.val.1 d i.2.val hi.2.1 hmain
  have hF := (actualSharedResidue_fixed i).trans hredF.symm
  have ha := (actualSharedResidue_aux i).trans
    (canonicalPrimeResidue_mod_aux A (preSieveCutoff sieveDimension) e i.1.val.1 d i.2.val hi.2.1 hmain).symm
  have hFa := Nat.mod_lcm hF ha
  rw [(actualSharedAux_coprime_fixed i).symm.lcm_eq_mul] at hFa
  letI : NeZero (i.1.val.2 * short) := ⟨hi.2.2.2.1.ne'⟩
  have hclass := canonicalPrimeResidue_common_wf_class A (preSieveCutoff sieveDimension) e
    i.1.val.1 i.1.val.1 (i.1.val.2 * short) d i.2.val i.2.val d hi.2.1 hi.2.1
    hi.2.2.2.2.1 hmain hi.2.2.2.2.2 (hi.2.2.2.2.2.of_dvd_right hd') hd' (dvd_refl d)
  have hc : actualDensityResidue i ≡
      canonicalPrimeResidue A (preSieveCutoff sieveDimension) e i.1.val.1 d i.2.val hi.2.1 hmain [MOD d] := by
    simpa only [actualDensityResidue] using hclass
  have hh := Nat.mod_lcm hFa hc
  rw [((actualSharedMain_coprime_fixed_aux i).of_dvd_left hd).symm.lcm_eq_mul] at hh
  exact hh

end

end Erdos287.PairPrimeMoment
