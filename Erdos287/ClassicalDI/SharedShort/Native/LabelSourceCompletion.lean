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
import Erdos287.ClassicalDI.SharedShort.Native.ClassAnnuliSmoothing
import Erdos287.ClassicalDI.SharedShort.Native.ClassFamilySmoothing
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelPhysicalAnnuli
import Erdos287.ClassicalDI.SharedShort.Native.LabelPositiveExtension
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
import Erdos287.ClassicalDI.SharedShort.Native.LabelSourcePartition
import Erdos287.ClassicalDI.SharedShort.Native.LabelClassData
import Erdos287.ClassicalDI.SharedShort.Native.ClassSmoothedMass
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelSourcePartition
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelClassData
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ClassSmoothedMass

namespace Erdos287.ClassicalDI.SharedShort.Native
noncomputable section
open PairPrimeMoment Finset
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots Dispersion.zeroModeFixedModulus
  actualSharedLabelSquaredSource sharedShortFrozenSmoothedFamily
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelSource_completed_smoothed_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (P : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (f : ArithmeticFunction ℂ) (mainBlock S V Kt Y : ℕ) (hS : 0 < S) (hV : 0 < V)
    (Qs Ns Hs : Finset ℕ) (hQs : ∀ q ∈ Qs, 0 < q)
    (hNs : Ns ⊆ Ico V (2 * V)) (hHs : Hs ⊆ Icc 1 Y)
    (haux : ∀ p ∈ P, p.1.val.1 ∈ Qs ∧ p.2.val.1 ∈ Qs)
    (G : ℝ) (hG : ∀ p ∈ P, (Nat.gcd p.1.val.1 p.2.val.1 : ℝ) ≤ G)
    (Ms Ts : Finset ℕ+) (hMs : ∀ m ∈ Ms, (V : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * V)
    (hTs : ∀ t ∈ Ts, (t : ℕ) ≤ Kt) (dL dR ℓ : ℕ+)
    (hcap : 4 * ((2 : ℝ) ^ mainBlock / S) * V ≤ N ^ (3 : ℕ))
    (β : ℕ → ℕ → ℕ → ℕ → ℂ) (τ x y : ℝ) (a : ℤ) :
    (∑ l ∈ P, ∑ m ∈ Ms, ∑ t ∈ Ts,
      if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
        (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ (β l.1.val.1 l.2.val.1 t) τ x y (a * t)).re else 0) ≤
      N ^ DITail.omega * ∑ cl ∈ actualSharedLabelClasses (actualSharedActiveLabelPairs P f mainBlock S),
        actualSharedClassSmoothedMass (A := A) (e := e) mainBlock S V Kt ℓ Qs Ns Hs dL dR β τ x y a Y G cl := by
  rw [actualSharedLabelSource_active_classes P f mainBlock S Ms Ts Ns Hs dL dR ℓ β τ x y a, mul_sum]
  apply sum_le_sum
  intro cl hcl
  let P₀ := (actualSharedActiveLabelPairs P f mainBlock S).filter (fun l ↦ actualSharedLabelClass l.1 l.2 = cl)
  have hd := actualSharedLabelClass_data (actualSharedActiveLabelPairs P f mainBlock S) cl hcl
  have hsub : P₀ ⊆ P := fun l hl ↦ (mem_filter.mp (mem_filter.mp hl).1).1
  have hclass : ∀ l ∈ P₀, actualSharedLabelClass l.1 l.2 = cl := fun l hl ↦ (mem_filter.mp hl).2
  have hband : ∀ l ∈ P₀, actualSharedLabelDyadicBand mainBlock S l.1 ∧ actualSharedLabelDyadicBand mainBlock S l.2 := by
    intro l hl
    have hh := (mem_filter.mp (mem_filter.mp hl).1).2
    exact ⟨hh.1.2, hh.2.2⟩
  have hR : 0 < (2 : ℝ) ^ mainBlock / S := div_pos (by positivity) (by exact_mod_cast hS)
  have hCcap : 8 * ((((2 : ℝ) ^ mainBlock / S) / (2 * cl.mainRight)) * V) ≤ N ^ (3 : ℕ) := by
    have hbR : (1 : ℝ) ≤ cl.mainRight := by exact_mod_cast hd.2.2.2.2.1
    have hden : (2 : ℝ) ≤ 2 * cl.mainRight := by linarith only [hbR]
    have hh := div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 2) hden
    have he := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg V)
    nlinarith only [he, hcap]
  let F (t : ℕ) : ℝ := ∑ l ∈ P₀, ∑ m ∈ Ms,
    (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ (β l.1.val.1 l.2.val.1 t) τ x y (a * t)).re
  have hF : ∀ t ∈ Icc 1 Kt, 0 ≤ F t := by
    intro t ht
    apply sum_nonneg
    intro l hl
    apply sum_nonneg
    intro m hm
    exact actualSharedLabelSquaredSource_re_nonneg Ns Hs l.1 l.2 dL dR m t ℓ (mem_Icc.mp ht).1 ℓ.pos _ _ _ _ _
  have hTs' : Ts.image (fun t : ℕ+ ↦ (t : ℕ)) ⊆ Icc 1 Kt := by
    intro t ht
    obtain ⟨tt, htt, heq⟩ := mem_image.mp ht
    rw [← heq]
    exact mem_Icc.mpr ⟨tt.pos, hTs tt htt⟩
  calc
    _ = ∑ t ∈ Ts.image (fun t : ℕ+ ↦ (t : ℕ)), F t := (sharedShort_pnat_image_sum Ts F).symm
    _ ≤ ∑ t ∈ Icc 1 Kt, F t := sum_le_sum_of_subset_of_nonneg hTs' (fun t ht hnot ↦ hF t ht)
    _ ≤ _ := actualSharedLabelSquaredSource_annuli_M0 hN P₀ cl hd.1 hd.2.1 hd.2.2.1 hclass
      (fun l hl ↦ hG l (hsub hl)) hd.2.2.2.1 hd.2.2.2.2.1 mainBlock S hS Qs hQs
      (fun l hl ↦ haux l (hsub hl)) hband Ms Ns Hs (sharedShortUniformProductLevels V)
      (sharedShortUniformFrequencies a Kt V Y) Kt dL dR ℓ V (by exact_mod_cast hV) hMs hCcap β τ x y a
      (fun q₁ hq₁ q₂ hq₂ t ht p hp ↦ sharedShortUniformProductLevels_support Ns V _ hNs p hp)
      (fun q₁ hq₁ q₂ hq₂ t ht p hp hp' hhp' ↦ sharedShortUniformFrequencies_support Ns Hs Kt V Y _ _ t a hNs hHs ht p hp' hp hhp')

end
end Erdos287.ClassicalDI.SharedShort.Native
