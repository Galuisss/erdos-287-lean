import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonDivisorBaseTransport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BaseGatedPhase
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualFullData

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedBaseModulus actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedReducedCoefficient actualSharedFrozenBaseRoot actualSharedIntegerBase actualSharedBaseGates

set_option maxHeartbeats 20000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ} {s : ℕ}

theorem actualSharedFixedBaseGate_dilate (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (d m n : ℕ)
    (hd : d.Coprime (actualSharedBaseModulus i z)) :
    actualSharedFixedBaseGate i z (d * m) (d * n) ↔ actualSharedFixedBaseGate i z m n := by
  letI : NeZero (actualSharedBaseModulus i z) := ⟨(actualSharedBaseModulus_pos i z).ne'⟩
  rw [actualSharedFixedBaseGate_eq, actualSharedFixedBaseGate_eq]
  exact PrimitiveBaseGates.equal_modulus_gate_dilate (actualSharedBaseGates i z)
    (actualSharedBaseModulus i z) d m n (by unfold actualSharedBaseGates; rfl)
    (by unfold actualSharedBaseGates; rfl) hd

theorem actualSharedIntegerBase_dilate (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (d m : ℕ)
    (hd : d.Coprime (actualSharedFixedModulus i z)) (hm : m.Coprime (actualSharedFixedModulus i z)) :
    (((d : ℤ) * actualSharedIntegerBase i z (d * m) : ℤ) : ZMod (actualSharedFixedModulus i z)) =
      (actualSharedIntegerBase i z m : ZMod (actualSharedFixedModulus i z)) := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero i.1.val.2 := ⟨(Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1).ne'⟩
  unfold actualSharedIntegerBase actualSharedFrozenBaseRoot
  exact reciprocalBaseCoordinate_val_dilate (actualSharedFixedModulus i z)
    (A.primeSlopes (e (.inl 1))) (actualSharedReducedCoefficient i i.1.val.2 (dvd_refl _)) d m hd hm

theorem actualSharedIntegerBase_gcd (i z : Dispersion.ActualDensityRoot A e N Aux WF s) (m n : ℕ)
    (hm : m.Coprime (Dispersion.actualDensityModulus i)) :
    ((((Nat.gcd m n : ℕ) : ℤ) * actualSharedIntegerBase i z m : ℤ) : ZMod (actualSharedFixedModulus i z)) =
      (actualSharedIntegerBase i z (m / Nat.gcd m n) : ZMod (actualSharedFixedModulus i z)) := by
  have hd := (actualSharedLeft_coprime_fixed i z m hm).of_dvd_left (Nat.gcd_dvd_left m n)
  have hm' := hm.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m n))
  have he := actualSharedIntegerBase_dilate i z (Nat.gcd m n) (m / Nat.gcd m n) hd
    (actualSharedLeft_coprime_fixed i z (m / Nat.gcd m n) hm')
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)] using he

end

end Erdos287.ClassicalDI.SharedShort.Native
