import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ExpandedNativeDictionary

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff zeroModeFixedModulus

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelOverlap (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  Nat.gcd (l.val.1 * l.val.2) (z.val.1 * z.val.2)

def actualSharedLabelAuxPrimitive (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  l.val.1 / Nat.gcd (actualSharedLabelOverlap l z) l.val.1

def actualSharedLabelLongPrimitive (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  l.val.2 / Nat.gcd (actualSharedLabelOverlap l z) l.val.2

def actualSharedLabelFixedModulus (l z : ActualDensityLabel A e N Aux WF 1) : ℕ :=
  A.primeSlopes (e (.inl 1)) * zeroModeFixedModulus A (e (.inl 0)) * actualSharedLabelOverlap l z

def actualSharedLabelExpandedClassPeriod (l z : ActualDensityLabel A e N Aux WF 1) (dL dR : ℕ) : ℕ :=
  actualSharedLabelFixedModulus l z * (actualSharedLabelAuxPrimitive l z * dR) *
    (actualSharedLabelAuxPrimitive z l * dL)

def actualSharedLabelStaticPeriod (l z : ActualDensityLabel A e N Aux WF 1) (short : ℕ) : ℕ :=
  (zeroModeFixedModulus A (e (.inl 0)) * actualSharedLabelOverlap l z) *
    ((l.val.1 * l.val.2) / actualSharedLabelOverlap l z) *
    ((z.val.1 * z.val.2) / actualSharedLabelOverlap z l) * short

theorem actualSharedLabelOverlap_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelOverlap l z :=
  Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero)
    (Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1))

theorem actualSharedLabelAuxPrimitive_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelAuxPrimitive l z := by
  have ha := Nat.pos_of_ne_zero (actualDensityLabel_good l).1.ne_zero
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ ha)

theorem actualSharedLabelLongPrimitive_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelLongPrimitive l z := by
  have hr := Nat.pos_of_mul_pos_right (actualDensityLabel_good l).2.2.2.1
  exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hr)

theorem actualSharedLabelFixedModulus_pos (l z : ActualDensityLabel A e N Aux WF 1) :
    0 < actualSharedLabelFixedModulus l z :=
  Nat.mul_pos (Nat.mul_pos (A.primeSlopes_pos _) (zeroModeFixedModulus_pos A (e (.inl 0))))
    (actualSharedLabelOverlap_pos l z)

theorem actualSharedLabelExpandedClassPeriod_pos (l z : ActualDensityLabel A e N Aux WF 1)
    (dL dR : ℕ) [NeZero dL] [NeZero dR] : 0 < actualSharedLabelExpandedClassPeriod l z dL dR :=
  Nat.mul_pos (Nat.mul_pos (actualSharedLabelFixedModulus_pos l z)
    (Nat.mul_pos (actualSharedLabelAuxPrimitive_pos l z) (NeZero.pos dR)))
    (Nat.mul_pos (actualSharedLabelAuxPrimitive_pos z l) (NeZero.pos dL))

theorem actualSharedOverlap_eq_label (i z : ActualDensityRoot A e N Aux WF 1) :
    actualSharedOverlap i z = actualSharedLabelOverlap i.1 z.1 := rfl

theorem actualSharedAuxPrimitive_eq_label (i z : ActualDensityRoot A e N Aux WF 1) :
    actualSharedAuxPrimitive i z = actualSharedLabelAuxPrimitive i.1 z.1 := rfl

theorem actualSharedLongPrimitive_eq_label (i z : ActualDensityRoot A e N Aux WF 1) :
    actualSharedLongPrimitive i z = actualSharedLabelLongPrimitive i.1 z.1 := rfl

theorem actualSharedFixedModulus_eq_label (i z : ActualDensityRoot A e N Aux WF 1) :
    actualSharedFixedModulus i z = actualSharedLabelFixedModulus i.1 z.1 := rfl

theorem actualSharedExpandedClassPeriod_eq_label (i z : ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    actualSharedExpandedClassPeriod i z dL dR = actualSharedLabelExpandedClassPeriod i.1 z.1 dL dR := rfl

theorem actualSharedStaticPeriod_eq_label (i z : ActualDensityRoot A e N Aux WF 1) (short : ℕ) :
    actualSharedStaticPeriod i z short = actualSharedLabelStaticPeriod i.1 z.1 short := rfl

end
end Erdos287.PairPrimeMoment
