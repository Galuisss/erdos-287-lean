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
import Erdos287.ClassicalDI.SharedShort.Native.ActualLcmEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ExpandedClassSource
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ActualLcmEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalMerge

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  Dispersion.actualDensityResidue Dispersion.actualDensityModulus Dispersion.zeroModeFixedModulus
  actualSharedFixedModulus actualSharedAuxPrimitive actualSharedLongPrimitive actualSharedBaseModulus
  actualSharedIntegerMain actualSharedIntegerAux actualSharedIntegerBase actualSharedExpandedClassPeriod

set_option maxHeartbeats 40000

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedExpandedClassPeriod_pos (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR : ℕ) [NeZero dL] [NeZero dR] : 0 < actualSharedExpandedClassPeriod i z dL dR := by
  unfold actualSharedExpandedClassPeriod
  exact Nat.mul_pos (Nat.mul_pos (actualSharedFixedModulus_pos i z)
    (Nat.mul_pos (actualSharedAuxPrimitive_pos i z) (NeZero.pos dR)))
    (Nat.mul_pos (actualSharedAuxPrimitive_pos z i) (NeZero.pos dL))

theorem actualSharedExpandedClassPeriod_aux_lcm_dvd (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR : ℕ) :
    Nat.lcm i.1.val.1 z.1.val.1 ∣ actualSharedExpandedClassPeriod i z dL dR := by
  rw [actualSharedExpandedClassPeriod_eq]
  exact (actualSharedClassPeriod_aux_lcm_dvd i z).trans (dvd_mul_left _ _)

theorem actualSharedExpandedSquaredSource_re_nonneg (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    0 ≤ (actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ β τ x y scale).re := by
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedExpandedSquaredSource
  exact sharedShortSquaredKernelSource_re_nonneg
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    Ns Hs (t * ℓ) (actualSharedExpandedClassPeriod i z dL dR) (Nat.mul_pos ht hℓ)
    (actualSharedExpandedClassPeriod_pos i z dL dR) β τ x y scale

def actualSharedExpandedNativeKernel (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (dL dR m k : ℕ) [NeZero dL] [NeZero dR] [NeZero m] (w : ℤ) : ℂ := by
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  exact typeISecondNativeKernel (sharedWFNativeC (actualSharedLongPrimitive z i) m)
    (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    ((actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) * k) w (actualSharedLongPrimitive i z)

theorem actualSharedExpandedSquaredSource_eq_native_columns (Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (β : ℕ → ℂ) (τ x y : ℝ) (scale : ℤ) :
    actualSharedExpandedSquaredSource Ns Hs i z dL dR m t ℓ β τ x y scale =
      ∑ k ∈ sharedShortNativeProductLevels Ns (t * ℓ * actualSharedExpandedClassPeriod i z dL dR),
        ∑ w ∈ sharedShortNativeFrequencies Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR)
          (actualSharedExpandedClassPeriod i z dL dR) scale,
          sharedShortProductColumn Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR)
            (actualSharedExpandedClassPeriod i z dL dR) β τ x y scale k w *
              actualSharedExpandedNativeKernel i z dL dR m k w := by
  letI : NeZero (actualSharedAuxPrimitive z i) := ⟨(actualSharedAuxPrimitive_pos z i).ne'⟩
  letI : NeZero (actualSharedLongPrimitive z i) := ⟨(actualSharedLongPrimitive_pos z i).ne'⟩
  unfold actualSharedExpandedSquaredSource actualSharedExpandedNativeKernel
  exact sharedShortSquaredKernelSource_eq_productColumns
    (sharedWFNativeC (actualSharedLongPrimitive z i) m) (sharedWFNativeV (actualSharedAuxPrimitive z i * dL))
    (actualSharedFixedModulus i z * (actualSharedAuxPrimitive i z * dR)) (actualSharedLongPrimitive i z)
    Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR) (actualSharedExpandedClassPeriod i z dL dR)
    β τ x y scale
    (sharedShortNativeProductLevels Ns (t * ℓ * actualSharedExpandedClassPeriod i z dL dR))
    (sharedShortNativeFrequencies Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR)
      (actualSharedExpandedClassPeriod i z dL dR) scale)
    (fun p hp ↦ mem_image.mpr ⟨p, hp, rfl⟩)
    (fun p hp h hh ↦ mem_image.mpr ⟨(p, h), mem_product.mpr ⟨hp, hh⟩, rfl⟩)

theorem actualSharedExpandedClassRow_native_columns (Ng Hg Ns Hs : Finset ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (dL dR m t ℓ : ℕ)
    [NeZero dL] [NeZero dR] [NeZero m] (ht : 0 < t) (hℓ : 0 < ℓ)
    (sign : ℤ) (s : ℕ → ℕ) (β : ℕ → ℂ) (τ x y : ℝ) :
    ‖actualSharedExpandedClassRow Ng Hg Ns Hs i z dL dR m t ℓ sign s β τ x y‖ ^ 2 ≤
      (actualSharedExpandedClassPeriod i z dL dR : ℝ) ^ 2 *
        (∑ k ∈ sharedShortNativeProductLevels Ns (t * ℓ * actualSharedExpandedClassPeriod i z dL dR),
          ∑ w ∈ sharedShortNativeFrequencies Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR)
            (actualSharedExpandedClassPeriod i z dL dR) (sign * actualSharedIntegerMain A e * t),
            sharedShortProductColumn Ns Hs (t * ℓ * actualSharedExpandedClassPeriod i z dL dR)
              (actualSharedExpandedClassPeriod i z dL dR) β τ x y (sign * actualSharedIntegerMain A e * t) k w *
                actualSharedExpandedNativeKernel i z dL dR m k w).re := by
  rw [← actualSharedExpandedSquaredSource_eq_native_columns]
  exact actualSharedExpandedClassRow_cauchy Ng Hg Ns Hs i z dL dR m t ℓ ht hℓ sign s β τ x y

end

end Erdos287.ClassicalDI.SharedShort.Native
