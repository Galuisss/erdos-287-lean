import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorSupport
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.ActualCoprime
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullData
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullPhase
import Erdos287.ClassicalDI.SharedShort.Native.ActualFullProfile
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
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.IntervalRestriction
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ExpandedClassSource

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedBaseModulus
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedExpandedClassPeriod

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedExpandedClassRow_interval_fourier (q : ℕ) [NeZero q]
    (Ns Hs : Finset ℕ) (hNs : ∀ n ∈ Ns, n < q) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (sign : ℤ) (s : ℕ → ℕ) (β : ℕ → ℂ) (τ x y : ℝ) (lower upper : ℤ) :
    actualSharedExpandedClassRow
      (Ns.filter (fun n : ℕ ↦ (lower ≤ (n : ℤ) ∧ (n : ℤ) < upper) ∧ n ≡ m [MOD t])) Hs
      (Ns.filter (fun n : ℕ ↦ (lower ≤ (n : ℤ) ∧ (n : ℤ) < upper) ∧ n ≡ m [MOD t])) Hs
      i z dL dR m t ℓ sign s β τ x y =
      ∑ ξ : ZMod q, typeIISharedIntervalCoefficient q lower upper ξ *
        actualSharedExpandedClassRow
          (Ns.filter (fun n : ℕ ↦ (lower ≤ (n : ℤ) ∧ (n : ℤ) < upper) ∧ n ≡ m [MOD t])) Hs Ns Hs
          i z dL dR m t ℓ sign s (sharedShortIntervalTwist q ξ β) τ x y := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedExpandedClassRow
  rw [← sharedShortIntervalClassRow_eq_progression_restricted Ns Hs (actualSharedBaseGates i z)
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m t ℓ
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) sign s
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    β τ x y (sign * actualSharedIntegerMain A e * t) lower upper]
  exact sharedShortIntervalClassRow_fourier q _ Hs Ns Hs hNs (actualSharedBaseGates i z)
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m t ℓ
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) sign s
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    β τ x y (sign * actualSharedIntegerMain A e * t) lower upper

theorem actualSharedFrozenCommonProfileIntegrand_interval_row (q : ℕ) [NeZero q]
    (Ns Hs : Finset ℕ) (hNs : ∀ n ∈ Ns, n < q) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t)
    (sign : ℤ) (s : ℕ → ℕ) (lower upper : ℤ)
    (hgap : ∀ n : ℕ, n ∈ Ns.filter (fun n : ℕ ↦ (lower ≤ (n : ℤ) ∧ (n : ℤ) < upper) ∧ n ≡ m [MOD t]) →
      (m : ℤ) - n = (s n : ℤ) * t)
    (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hC : Cmin ≤ C) (hCC : C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (β γ : ℕ → ℂ) (p : ℝ × ℝ) (x y : ℝ) :
    (∑ nh ∈ sharedShortCompatibleCarrier
      (Ns.filter (fun n : ℕ ↦ (lower ≤ (n : ℤ) ∧ (n : ℤ) < upper) ∧ n ≡ m [MOD t])) Hs (t * ℓ) m,
      if (actualSharedBaseGates i z).gate m nh.1 ∧ (s nh.1).Coprime (actualSharedExpandedClassPeriod i z dL dR) then
        actualSharedFrozenCommonProfileIntegrand i z (s nh.1) dL dR m nh.1 t (sign * (nh.2 : ℤ))
          DICutoff.order r M C hw hL hR β γ p x y else 0) =
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR)
        (typeILogWindowSchwartz r hw hL hR) M T Cmin Cmax p y : ℂ) *
        typeIISharedTranslatedOuterAmplitude (typeILogWindowSchwartz r hw hL hR)
          (typeILogWindowSchwartz r hw hL hR)
          ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * M * m))
          M T Cmin Cmax C t m p x y *
        mellinTwistedCoefficient p.1 β m *
        ∑ ξ : ZMod q, typeIISharedIntervalCoefficient q lower upper ξ *
          actualSharedExpandedClassRow
            (Ns.filter (fun n : ℕ ↦ (lower ≤ (n : ℤ) ∧ (n : ℤ) < upper) ∧ n ≡ m [MOD t])) Hs Ns Hs
            i z dL dR m t ℓ sign s (sharedShortIntervalTwist q ξ (fun n : ℕ ↦ star (γ n)))
            (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) := by
  rw [actualSharedFrozenCommonProfileIntegrand_class_row _ Hs i z dL dR m t ℓ ht sign s hgap r
    hM hT hCmin hC hCC htT htt hw hL hR β γ p x y,
    actualSharedExpandedClassRow_interval_fourier q Ns Hs hNs i z dL dR m t ℓ sign s]

end
end Erdos287.ClassicalDI.SharedShort.Native
