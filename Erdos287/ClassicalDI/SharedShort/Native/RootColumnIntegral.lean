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
import Erdos287.ClassicalDI.SharedShort.Native.LabelBand
import Erdos287.ClassicalDI.SharedShort.Native.LabelEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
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
import Erdos287.ClassicalDI.SharedShort.Native.CommonRowIntegrable
import Erdos287.ClassicalDI.SharedShort.Native.GlobalRootCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonRowIntegrable
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GlobalRootCauchy

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order Dispersion.actualDensityLabels retainedAuxiliaryRoots
  Dispersion.actualDensityModulus Dispersion.actualDensityResidue Dispersion.actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedBeyondBVProfileRowIntegrand actualSharedBeyondBVKernelRow

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedCompletedRootColumn_profile_point
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (d : ℕ) (dL dR m t ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin) (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (p : ℝ × ℝ) (x y : ℝ) :
    (∑ a, ∑ b, actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩
      d dL dR m t ℓ sign DICutoff.order r M C hw hL hR (p, (x, y))) =
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
        ((d : ℝ) * M) T Cmin Cmax p y : ℂ) *
      actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l z d dL dR m t ℓ sign r M T Cmin Cmax C hw hL hR p x y := by
  simp only [actualSharedCompletedRootColumn, mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [actualSharedBeyondBVProfileRowIntegrand_weight_core hN mainBlock S f β Ns Hs qF hNs ⟨l, a⟩ ⟨z, b⟩
    d dL dR m t ℓ hd t.pos hS sign r hM hT hCmin hC hCC htT htt hw hL hR]
  ring

theorem actualSharedCompletedRootColumn_eq_integral
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ) (f : ArithmeticFunction ℂ) (β : ℕ → ℂ)
    (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF] (hNs : ∀ k ∈ Ns, k < qF)
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : l.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (hz : z.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (d : ℕ) (dL dR m t ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S) (sign : ℤ) (r : ℕ)
    {M T Cmin Cmax C w L R : ℝ} (hM : 0 < M) (hC₀ : 0 < C) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T) (U : ℝ) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) :
    (∑ a, ∑ b, actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩
      d dL dR m t ℓ sign DICutoff.order r M C U hw hL hR) =
    ∫ q : (ℝ × ℝ) × (ℝ × ℝ),
      (typeIISharedProfileWeight (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)
        ((d : ℝ) * M) T Cmin Cmax q.1 q.2.2 : ℂ) *
      actualSharedCompletedRootColumn hN mainBlock S f f β Ns Hs qF l z d dL dR m t ℓ sign r M T Cmin Cmax C hw hL hR q.1 q.2.1 q.2.2
      ∂((volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)) := by
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod ((volume.restrict (Ioc 0 U)).prod volume)
  let F (a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1})
      (b : {b : ℕ // b ∈ retainedAuxiliaryRoots A e z.val.1}) (q : (ℝ × ℝ) × (ℝ × ℝ)) :=
    actualSharedBeyondBVProfileRowIntegrand hN mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩
      d dL dR m t ℓ sign DICutoff.order r M C hw hL hR q
  have hi (a b) : Integrable (F a b) μ := actualSharedBeyondBVProfileRowIntegrand_joint_integrable hN mainBlock S f β Ns Hs
    ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ hd t.pos sign r hM hC₀ U hw hL hR
  calc
    _ = ∑ a, ∑ b, ∫ q, F a b q ∂μ := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      rw [actualSharedBeyondBVKernelRow_eq_integral hN auxBlock mainBlock S f β Ns Hs ⟨l, a⟩ ⟨z, b⟩ hl hz
        d dL dR m t ℓ hd t.pos hS sign r hM hC₀ hw hL hR]
      exact (sharedShort_profile_integral_eq_product (F a b) U (hi a b)).symm
    _ = ∫ q, ∑ a, ∑ b, F a b q ∂μ := by
      calc
        _ = ∑ a, ∫ q, ∑ b, F a b q ∂μ := by
          apply sum_congr rfl
          intro a ha
          exact (integral_finset_sum univ (fun b hb ↦ hi a b)).symm
        _ = _ := (integral_finset_sum univ (fun a ha ↦ integrable_finset_sum univ (fun b hb ↦ hi a b))).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun q ↦ actualSharedCompletedRootColumn_profile_point hN mainBlock S f β Ns Hs qF hNs l z
        d dL dR m t ℓ hd hS sign r hM hT hCmin hC hCC htT htt hw hL hR q.1 q.2.1 q.2.2

end
end Erdos287.ClassicalDI.SharedShort.Native
