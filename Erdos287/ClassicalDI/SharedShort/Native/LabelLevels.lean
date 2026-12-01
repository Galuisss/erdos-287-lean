import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualLcmEnergy
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedNativeDictionary
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ExpandedNativeDictionary

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelOverlap (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) : ℕ :=
  Nat.gcd (l.val.1 * l.val.2) (z.val.1 * z.val.2)

def actualSharedLabelAuxPrimitive (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) : ℕ :=
  l.val.1 / Nat.gcd (actualSharedLabelOverlap l z) l.val.1

def actualSharedLabelLongPrimitive (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) : ℕ :=
  l.val.2 / Nat.gcd (actualSharedLabelOverlap l z) l.val.2

def actualSharedLabelFixedModulus (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) : ℕ :=
  A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedLabelOverlap l z

def actualSharedLabelExpandedClassPeriod (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (dL dR : ℕ) : ℕ :=
  actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR) *
    (actualSharedLabelAuxPrimitive z l * dL)

def actualSharedLabelStaticPeriod (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (short : ℕ) : ℕ :=
  (Dispersion.zeroModeFixedModulus A (e (.inl 0)) * actualSharedLabelOverlap l z) *
    ((l.val.1 * l.val.2) / actualSharedLabelOverlap l z) *
    ((z.val.1 * z.val.2) / actualSharedLabelOverlap z l) * short

theorem actualSharedLabelOverlap_pos (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelOverlap l z :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1))

theorem actualSharedLabelAuxPrimitive_pos (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelAuxPrimitive l z := by
  have ha := Nat.pos_of_ne_zero (Dispersion.actualDensityLabel_good l).1.ne_zero
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ ha)

theorem actualSharedLabelLongPrimitive_pos (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelLongPrimitive l z := by
  have hr := Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good l).2.2.2.1
  exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hr)

theorem actualSharedLabelFixedModulus_pos (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelFixedModulus l z :=
  Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (Dispersion.zeroModeFixedModulus_pos A (e (.inl 0))))
    (actualSharedLabelOverlap_pos l z)

theorem actualSharedLabelExpandedClassPeriod_pos (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (dL dR : ℕ) [NeZero dL] [NeZero dR] : 0 < actualSharedLabelExpandedClassPeriod l z dL dR :=
  Nat.mul_pos (Nat.mul_pos (actualSharedLabelFixedModulus_pos l z)
    (Nat.mul_pos (actualSharedLabelAuxPrimitive_pos l z) (NeZero.pos dR)))
    (Nat.mul_pos (actualSharedLabelAuxPrimitive_pos z l) (NeZero.pos dL))

theorem actualSharedOverlap_eq_label (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    actualSharedOverlap i z = actualSharedLabelOverlap i.1 z.1 := rfl

theorem actualSharedAuxPrimitive_eq_label (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    actualSharedAuxPrimitive i z = actualSharedLabelAuxPrimitive i.1 z.1 := rfl

theorem actualSharedLongPrimitive_eq_label (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    actualSharedLongPrimitive i z = actualSharedLabelLongPrimitive i.1 z.1 := rfl

theorem actualSharedFixedModulus_eq_label (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) :
    actualSharedFixedModulus i z = actualSharedLabelFixedModulus i.1 z.1 := rfl

theorem actualSharedExpandedClassPeriod_eq_label (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    actualSharedExpandedClassPeriod i z dL dR = actualSharedLabelExpandedClassPeriod i.1 z.1 dL dR := rfl

theorem actualSharedStaticPeriod_eq_label (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (short : ℕ) :
    actualSharedStaticPeriod i z short = actualSharedLabelStaticPeriod i.1 z.1 short := rfl

end
end Erdos287.ClassicalDI.SharedShort.Native
