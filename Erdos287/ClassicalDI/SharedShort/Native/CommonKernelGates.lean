import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualZeroPhase
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.SharedLevels
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusFixedSupport
import Erdos287.ClassicalDI.SharedShort.Native.ShortMobiusProduct
import Erdos287.ClassicalDI.SharedShort.Native.ShortSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonGated
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonUnits
import Erdos287.ClassicalDI.SharedShort.Native.StaticGates
import Erdos287.ClassicalDI.SharedShort.Native.StaticKernelSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticParameters
import Erdos287.ClassicalDI.SharedShort.Native.StaticPhase
import Erdos287.ClassicalDI.SharedShort.Native.StaticRoots
import Erdos287.ClassicalDI.SharedShort.Native.StaticSource
import Erdos287.ClassicalDI.SharedShort.Native.StaticSums
import Erdos287.ClassicalDI.SharedShort.Native.StaticSupport
import Erdos287.ClassicalDI.SharedShort.Native.StaticWeights
import Erdos287.ClassicalDI.SharedShort.Native.WFSupport
import Erdos287.ClassicalDI.SharedShort.Native.WeightPhase
import Erdos287.ClassicalDI.SharedShort.Native.WeightedBaseGate
import Erdos287.ClassicalDI.SharedShort.Native.RootSupport
import Erdos287.ClassicalDI.SharedShort.Frontend
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedStaticFrequency
import Erdos287.ClassicalDI.SharedShort.Native.StaticKernelProfile
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RelaxedStaticFrequency
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticKernelProfile

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem finite_four_gate_weight (p q r u v : Prop)
    [Decidable p] [Decidable q] [Decidable r] [Decidable u] [Decidable v]
    (a b : ℂ) (he : (p ∧ q ∧ r ∧ u) ↔ v) :
    (if p then if q then if r then a * (if u then b else 0) else 0 else 0 else 0) =
      if v then a * b else 0 := by
  by_cases hv : v
  · obtain ⟨hp, hq, hr, hu⟩ := he.mpr hv
    simp only [ite_eq_left hp, ite_eq_left hq, ite_eq_left hr, ite_eq_left hu, ite_eq_left hv]
  · by_cases hp : p
    · by_cases hq : q
      · by_cases hr : r
        · have hu : ¬u := fun hu ↦ hv (he.mp ⟨hp, hq, hr, hu⟩)
          simp only [ite_eq_left hp, ite_eq_left hq, ite_eq_left hr, ite_eq_right hu, ite_eq_right hv, mul_zero]
        · simp only [ite_eq_left hp, ite_eq_left hq, ite_eq_right hr, ite_eq_right hv]
      · simp only [ite_eq_left hp, ite_eq_right hq, ite_eq_right hv]
    · simp only [ite_eq_right hp, ite_eq_right hv]

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus Dispersion.actualDensityWeight SharedShort.actualPairCarrierRootWeight
  actualSharedFixedModulus actualSharedBaseModulus actualSharedPrimitive actualSharedAuxPrimitive actualSharedLongPrimitive
  actualSharedFrozenCommonExpression actualSharedClassPeriod actualSharedExpandedClassPeriod

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedCommonKernel_support (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (s d dL dR : ℕ) (hdLR : d = dL * dR) :
    (Dispersion.poissonLabelGood A e N s i.1.val.1 i.1.val.2 ∧
      Dispersion.poissonLabelGood A e N s z.1.val.1 z.1.val.2 ∧
      s.Coprime (actualSharedFixedModulus i z) ∧
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s)) ↔
      0 < s ∧ s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ∧
        d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) := by
  have he := actualSharedStaticSupport_iff i z s
  have hdK : d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ↔
      d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i) ∧ d.Coprime s :=
    Nat.coprime_mul_iff_right
  have hsD : s.Coprime (actualSharedExpandedClassPeriod i z dL dR) ↔
      s.Coprime d ∧ s.Coprime (actualSharedClassPeriod i z) := by
    rw [actualSharedExpandedClassPeriod_eq, ← hdLR, Nat.coprime_mul_iff_right]
  have hds : s.Coprime d ↔ d.Coprime s := Nat.coprime_comm
  rw [hdK, hsD]
  tauto

theorem actualSharedStaticCommonGatedExpression_of_common_gap
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (s d dL dR m n t : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (hd : 0 < d) (hs : 0 < s)
    (hdL : dL = sharedCommonLeft d m) (hdR : dR = sharedCommonRight d m) (hmn : m.Coprime n)
    (hgap : (m : ℤ) - n = (s : ℤ) * t) (h : ℤ) :
    actualSharedStaticCommonGatedExpression i z s (d * m) (d * n) (Nat.mul_pos hd (NeZero.pos m)) h =
      if d.Coprime (actualSharedBaseModulus i z * actualSharedPrimitive i z * actualSharedPrimitive z i * s) ∧
          actualSharedFixedBaseGate i z m n then
        actualSharedFrozenCommonExpression i z s dL dR m n t h else 0 := by
  have hgcd : Nat.gcd (d * m) (d * n) = d := by rw [Nat.gcd_mul_left, hmn.gcd_eq_one, mul_one]
  have hmdiv : d * m / d = m := Nat.mul_div_cancel_left m hd
  have hndiv : d * n / d = n := Nat.mul_div_cancel_left n hd
  have hg := sharedShortDifferenceQuotient_of_gap s m n t hs hgap
  change m ≡ n [MOD s] ∧ PairPrimeMoment.sharedShortDifferenceQuotient s m n = (t : ℤ) at hg
  subst dL
  subst dR
  unfold actualSharedStaticCommonGatedExpression actualSharedStaticCommonExpression
  simp only [hgcd, hmdiv, hndiv, ite_eq_left hg.1, hg.2]

end
end Erdos287.ClassicalDI.SharedShort.Native
