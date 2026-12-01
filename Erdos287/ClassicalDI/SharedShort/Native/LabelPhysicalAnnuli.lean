import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorBase
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorData
import Erdos287.ClassicalDI.SharedShort.Native.ActualCommonDivisorGates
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
import Erdos287.ClassicalDI.SharedShort.Native.ActualZeroPhase
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.BeyondBVClassInterval
import Erdos287.ClassicalDI.SharedShort.Native.BeyondBVCompatibleRow
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompatibleIntegral
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompatibleKernel
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompletedBand
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompletedCore
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompletedEnergy
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompletedProfile
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelGates
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelProfile
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelWeights
import Erdos287.ClassicalDI.SharedShort.Native.CommonProfileIntegrable
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedIntervalSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedNativeDictionary
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.ClassicalDI.SharedShort.Native.LabelBand
import Erdos287.ClassicalDI.SharedShort.Native.LabelClasses
import Erdos287.ClassicalDI.SharedShort.Native.LabelEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.ClassicalDI.SharedShort.Native.LabelSource
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedStaticFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RootCompletedEnergy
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
import Erdos287.ClassicalDI.SharedShort.Native.StaticKernelProfile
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
import Erdos287.ClassicalDI.SharedShort.Native.RootActiveEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelDivision
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalAnnuli
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootActiveEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelDivision

namespace Erdos287.ClassicalDI.SharedShort.Native
noncomputable section
open PairPrimeMoment Finset
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelDyadicBand_annulus (mainBlock S : ℕ) (hS : 0 < S)
    (l : Dispersion.ActualDensityLabel A e N Aux WF 1) (hl : actualSharedLabelDyadicBand mainBlock S l) :
    ((2 : ℝ) ^ mainBlock / S) / 2 ≤ (l.val.2 : ℝ) ∧
      (l.val.2 : ℝ) ≤ 2 * ((2 : ℝ) ^ mainBlock / S) := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo : (2 : ℝ) ^ mainBlock ≤ (l.val.2 : ℝ) * (2 * S) := by exact_mod_cast hl.1
  have hhi : (l.val.2 : ℝ) * S ≤ 2 * (2 : ℝ) ^ mainBlock := by
    have he : l.val.2 * S ≤ 2 * 2 ^ mainBlock := by simpa only [pow_succ, mul_comm] using hl.2.le
    exact_mod_cast he
  constructor
  · rw [div_div]
    apply (div_le_iff₀ (mul_pos hSR (by norm_num : (0 : ℝ) < 2))).mpr
    nlinarith only [hlo]
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ hSR).mpr hhi

theorem actualSharedDividedLabelPair_annuli
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hcl : ∀ p ∈ P, actualSharedLabelClass p.1 p.2 = cl)
    (hb₁ : 0 < cl.mainLeft) (hb₂ : 0 < cl.mainRight)
    (mainBlock S : ℕ) (hS : 0 < S) (Qs : Finset ℕ)
    (haux : ∀ p ∈ P, p.1.val.1 ∈ Qs ∧ p.2.val.1 ∈ Qs)
    (hband : ∀ p ∈ P, actualSharedLabelDyadicBand mainBlock S p.1 ∧ actualSharedLabelDyadicBand mainBlock S p.2) :
    ∀ p ∈ P, actualSharedDividedLabelPair cl.mainLeft cl.mainRight p ∈ (Qs ×ˢ Qs) ×ˢ
      (sharedShortPhysicalRSet (((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainLeft)) ×ˢ
        sharedShortPhysicalRSet (((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight))) := by
  intro p hp
  have hleft := congrArg SharedShortLabelClass.mainLeft (hcl p hp)
  have hright := congrArg SharedShortLabelClass.mainRight (hcl p hp)
  change Nat.gcd (actualSharedLabelOverlap p.1 p.2) p.1.val.2 = cl.mainLeft at hleft
  change Nat.gcd (actualSharedLabelOverlap p.1 p.2) p.2.val.2 = cl.mainRight at hright
  have hd₁ : cl.mainLeft ∣ p.1.val.2 := hleft ▸ Nat.gcd_dvd_right _ _
  have hd₂ : cl.mainRight ∣ p.2.val.2 := hright ▸ Nat.gcd_dvd_right _ _
  have hR : 0 < (2 : ℝ) ^ mainBlock / S := div_pos (by positivity) (by exact_mod_cast hS)
  exact mem_product.mpr ⟨mem_product.mpr (haux p hp), mem_product.mpr
    ⟨sharedShort_divided_annulus hR cl.mainLeft p.1.val.2 hb₁ hd₁
      (actualSharedLabelDyadicBand_annulus mainBlock S hS p.1 (hband p hp).1),
    sharedShort_divided_annulus hR cl.mainRight p.2.val.2 hb₂ hd₂
      (actualSharedLabelDyadicBand_annulus mainBlock S hS p.2 (hband p hp).2)⟩⟩

end
end Erdos287.ClassicalDI.SharedShort.Native
