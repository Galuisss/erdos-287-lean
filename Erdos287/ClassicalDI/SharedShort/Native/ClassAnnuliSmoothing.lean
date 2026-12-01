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
import Erdos287.ClassicalDI.SharedShort.Native.ClassSourceSmoothing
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
import Erdos287.ClassicalDI.SharedShort.Native.FrozenPhysical
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.LabelArithmeticInequalities
import Erdos287.ClassicalDI.SharedShort.Native.LabelBand
import Erdos287.ClassicalDI.SharedShort.Native.LabelClasses
import Erdos287.ClassicalDI.SharedShort.Native.LabelDivision
import Erdos287.ClassicalDI.SharedShort.Native.LabelEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelFrozenSource
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.ClassicalDI.SharedShort.Native.LabelPositiveExtension
import Erdos287.ClassicalDI.SharedShort.Native.LabelSource
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedStaticFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RootActiveEnergy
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
import Erdos287.ClassicalDI.SharedShort.Native.ClassFamilySmoothing
import Erdos287.ClassicalDI.SharedShort.Native.LabelPhysicalAnnuli
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.PhysicalAnnuliBudget
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassFamilySmoothing
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelPhysicalAnnuli

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  preSieveModulus preSieveCutoff Dispersion.zeroModeFixedModulus actualSharedLabelSquaredSource
  PairPrimeMoment.sharedShortFrozenPhysicalSource sharedShortFrozenSmoothedSource sharedShortFrozenSmoothedFamily

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSquaredSource_annuli_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (cl : SharedShortLabelClass) (hg : 0 < cl.overlap) (ha₁ : 0 < cl.auxLeft) (ha₂ : 0 < cl.auxRight)
    (hcl : ∀ p ∈ P, actualSharedLabelClass p.1 p.2 = cl) {G : ℝ}
    (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ G)
    (hb₁ : 0 < cl.mainLeft) (hb₂ : 0 < cl.mainRight) (mainBlock S : ℕ) (hS : 0 < S)
    (Qs : Finset ℕ) (hQs : ∀ q ∈ Qs, 0 < q)
    (haux : ∀ p ∈ P, p.1.val.1 ∈ Qs ∧ p.2.val.1 ∈ Qs)
    (hband : ∀ p ∈ P, actualSharedLabelDyadicBand mainBlock S p.1 ∧ actualSharedLabelDyadicBand mainBlock S p.2)
    (Ms : Finset ℕ+) (Ns Hs K : Finset ℕ) (W : Finset ℤ) (Kt : ℕ) (dL dR ℓ : ℕ+)
    (V : ℝ) (hV : 0 < V) (hMs : ∀ m ∈ Ms, V ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V)
    (hCcap : 8 * ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V) ≤ N ^ (3 : ℕ))
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ)
    (hK : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂), p.1 * p.2 ∈ K)
    (hW : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ t ∈ Icc 1 Kt,
      ∀ p ∈ typeIISharedPairs Ns (t * ℓ * sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
      ∀ hp ∈ typeIISharedPairs Hs (sharedShortMappedClassPeriod
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap) cl.auxLeft cl.auxRight dL dR q₁ q₂),
        (a * t) * typeIISharedDeterminant p.1 p.2 hp ∈ W) :
    (∑ t ∈ Icc 1 Kt, ∑ p ∈ P, ∑ m ∈ Ms, (actualSharedLabelSquaredSource Ns Hs p.1 p.2 dL dR m t ℓ
      (β p.1.val.1 p.2.val.1 t) τ x y (a * t)).re) ≤
      N ^ DITail.omega * (‖sharedShortFrozenSmoothedFamily (((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainLeft)) ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V)
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Qs K Kt ℓ Ns Hs W dL dR β τ x y a‖ +
      ‖sharedShortFrozenSmoothedFamily (((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainLeft)) (2 * ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V))
        (A.primeSlopes (e (.inl 1)) * Dispersion.zeroModeFixedModulus A (e (.inl 0)) * cl.overlap)
        cl G Qs K Kt ℓ Ns Hs W dL dR β τ x y a‖) := by
  let R₀ := (2 : ℝ) ^ mainBlock / S
  let D₁ := R₀ / (2 * cl.mainLeft)
  let D₂ := R₀ / (2 * cl.mainRight)
  let C₀ := D₂ * V
  have hR : 0 < R₀ := div_pos (by positivity) (by exact_mod_cast hS)
  have hD₁ : 0 < D₁ := div_pos hR (by positivity)
  have hD₂ : 0 < D₂ := div_pos hR (by positivity)
  have hC₀ : 0 < C₀ := mul_pos hD₂ hV
  apply actualSharedLabelSquaredSource_class_family_smooth P cl hg ha₁ ha₂ hcl hG Qs
    (sharedShortPhysicalRSet D₁) (sharedShortPhysicalRSet D₂) hQs
    (actualSharedDividedLabelPair_annuli P cl hcl hb₁ hb₂ mainBlock S hS Qs haux hband)
    Ms Ns Hs K W Kt dL dR ℓ hD₁ hC₀ (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _)
    (sharedShortPhysicalCSet C₀)
    (fun r hr ↦ (sharedShortPhysicalRSet_mem hD₁.le r).mp hr)
    (fun c hc ↦ (sharedShortPhysicalCSet_mem hC₀.le c).mp hc)
    (fun r hr m hm ↦ sharedShortPhysicalCSet_product hD₂ hV r m hr (hMs m hm))
    (sharedShortPhysicalCSet_divisor_M26 (Threshold.legacy_quarter_le hN) hC₀.le hCcap) β τ x y a hK hW

end
end Erdos287.ClassicalDI.SharedShort.Native
