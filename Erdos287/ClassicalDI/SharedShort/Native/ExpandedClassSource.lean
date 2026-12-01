import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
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
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonFullProfile
import Erdos287.ClassicalDI.SharedShort.Native.StaticCommonSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualCommonFullProfile
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.StaticCommonSupport
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ProfileClassSource

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedBaseModulus
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedExpandedClassPeriod

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedExpandedClassRow (Ng Hg Ns Hs : Finset ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (sign : ℤ) (s : ℕ → ℕ)
    (β : ℕ → ℂ) (τ x y : ℝ) : ℂ := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  exact sharedShortCompletedClassRow Ng Hg Ns Hs (actualSharedBaseGates i z)
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m t ℓ
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) sign s
    (sharedWFNativeC (actualSharedLongPrimitive z i) m)
    (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    β τ x y (sign * actualSharedIntegerMain A e * t)

def actualSharedExpandedSquaredSource (Ns Hs : Finset ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) : ℂ := by
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  exact sharedShortSquaredKernelSource (sharedWFNativeC (actualSharedLongPrimitive z i) m)
    (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR) (actualSharedExpandedClassPeriod i z dL dR)
    β τ x y scale

theorem actualSharedFrozenCommonProfileIntegrand_class_row
    (Ns Hs : Finset ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t)
    (sign : ℤ) (s : ℕ → ℕ) (hgap : ∀ n ∈ Ns, (m : ℤ) - n = (s n : ℤ) * t)
    (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hC : Cmin ≤ C) (hCC : C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (β γ : ℕ → ℂ) (p : ℝ × ℝ) (x y : ℝ) :
    (∑ nh ∈ sharedShortCompatibleCarrier Ns Hs (t * ℓ) m,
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
        actualSharedExpandedClassRow Ns Hs Ns Hs i z dL dR m t ℓ sign s (fun n ↦ star (γ n))
          (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  have hb : (actualSharedBaseGates i z).period ∣
      actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR) * (actualSharedAuxPrimitive z i * dL) := by
    simpa only [actualSharedExpandedClassPeriod] using actualSharedExpandedClassPeriod_base_dvd i z dL dR
  have he := sharedShort_profile_gated_class_source
    (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
    hM hT hCmin hC hCC htT htt Ns Hs (actualSharedBaseGates i z)
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m t ℓ ht hb
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) sign s hgap
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    ((actualSharedIntegerMain A e : ℝ) / ((A.primeSlopes (e (.inl 1)) : ℝ) * M * m))
    β γ p x y (sign * actualSharedIntegerMain A e * t)
  unfold actualSharedExpandedClassRow
  rw [← he]
  apply sum_congr rfl
  intro nh hnh
  unfold actualSharedFrozenCommonProfileIntegrand sharedWFFullProfileIntegrand PairPrimeMoment.sharedShortGatedClassPhase
  rw [sharedWF_reciprocal_eq_cell]
  simp only [Int.cast_mul, Int.cast_natCast]
  unfold actualSharedExpandedClassPeriod
  split_ifs <;> ring

theorem actualSharedExpandedClassRow_cauchy (Ng Hg Ns Hs : Finset ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (sign : ℤ) (s : ℕ → ℕ) (β : ℕ → ℂ) (τ x y : ℝ) :
    ‖actualSharedExpandedClassRow Ng Hg Ns Hs i z dL dR m t ℓ sign s β τ x y‖ ^ 2 ≤
      (actualSharedExpandedClassPeriod i z dL dR : ℝ) ^ 2 *
        (actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ β τ x y
          (sign * actualSharedIntegerMain A e * t)).re := by
  letI : NeZero (actualSharedFixedModulus i z) := ⟨(actualSharedFixedModulus_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive i z) := ⟨(actualSharedAuxPrimitive_pos i z).ne'⟩
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedExpandedClassRow actualSharedExpandedSquaredSource actualSharedExpandedClassPeriod
  exact sharedShortCompletedClassRow_cauchy Ng Hg Ns Hs (actualSharedBaseGates i z)
    (actualSharedFixedModulus i z) (actualSharedAuxPrimitive i z * dR) (actualSharedAuxPrimitive z i * dL)
    (actualSharedLongPrimitive i z) (actualSharedLongPrimitive z i) m t ℓ ht hℓ
    (actualSharedIntegerMain A e)
    (sharedAuxZeroLift (actualSharedAuxPrimitive i z) dR (actualSharedIntegerAux i))
    (sharedAuxZeroLift (actualSharedAuxPrimitive z i) dL (actualSharedIntegerAux z))
    (actualSharedIntegerBase i z m) sign s
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    β τ x y (sign * actualSharedIntegerMain A e * t)

end

end Erdos287.ClassicalDI.SharedShort.Native
