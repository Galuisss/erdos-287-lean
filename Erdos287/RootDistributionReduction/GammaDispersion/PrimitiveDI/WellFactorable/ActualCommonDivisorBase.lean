import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorBaseTransport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseGatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullData

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 DICutoff.order
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff actualDensityResidue actualDensityModulus zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerBase actualSharedBaseGates

set_option maxHeartbeats 20000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedFixedBaseGate_dilate (i z : ActualDensityRoot A e N Aux WF s) (d m n : ℕ)
    (hd : d.Coprime (actualSharedBaseModulus i z)) :
    actualSharedFixedBaseGate i z (d * m) (d * n) ↔ actualSharedFixedBaseGate i z m n := by
  letI : NeZero (actualSharedBaseModulus i z) := ⟨(actualSharedBaseModulus_pos i z).ne'⟩
  rw [actualSharedFixedBaseGate_eq, actualSharedFixedBaseGate_eq]
  exact PrimitiveBaseGates.equal_modulus_gate_dilate (actualSharedBaseGates i z)
    (actualSharedBaseModulus i z) d m n (by unfold actualSharedBaseGates; rfl)
    (by unfold actualSharedBaseGates; rfl) hd

theorem actualSharedIntegerBase_dilate (i z : ActualDensityRoot A e N Aux WF s) (d m : ℕ)
    (hd : d.Coprime (actualSharedFixedModulus i z)) (hm : m.Coprime (actualSharedFixedModulus i z)) :
    (((d : ℤ) * actualSharedIntegerBase i z (d * m) : ℤ) : ZMod (actualSharedFixedModulus i z)) =
      (actualSharedIntegerBase i z m : ZMod (actualSharedFixedModulus i z)) := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  unfold actualSharedIntegerBase actualSharedFrozenBaseRoot
  exact reciprocalBaseCoordinate_val_dilate (actualSharedFixedModulus i z)
    (A.primeSlopes (e (.inl 1))) (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) d m hd hm

theorem actualSharedIntegerBase_gcd (i z : ActualDensityRoot A e N Aux WF s) (m n : ℕ)
    (hm : m.Coprime (actualDensityModulus i)) :
    ((((Nat.gcd m n : ℕ) : ℤ) * actualSharedIntegerBase i z m : ℤ) : ZMod (actualSharedFixedModulus i z)) =
      (actualSharedIntegerBase i z (m / Nat.gcd m n) : ZMod (actualSharedFixedModulus i z)) := by
  have hd := (actualSharedLeft_coprime_fixed i z m hm).of_dvd_left (Nat.gcd_dvd_left m n)
  have hm' := hm.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n))
  have he := actualSharedIntegerBase_dilate i z (Nat.gcd m n) (m / Nat.gcd m n) hd
    (actualSharedLeft_coprime_fixed i z (m / Nat.gcd m n) hm')
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)] using he

end

end Erdos287.PairPrimeMoment
