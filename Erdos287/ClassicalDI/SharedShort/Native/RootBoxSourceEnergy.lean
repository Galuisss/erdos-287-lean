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
import Erdos287.ClassicalDI.SharedShort.Native.CommonRowIntegrable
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
import Erdos287.ClassicalDI.SharedShort.Native.GlobalRootCauchy
import Erdos287.ClassicalDI.SharedShort.Native.LabelBand
import Erdos287.ClassicalDI.SharedShort.Native.LabelEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.ClassicalDI.SharedShort.Native.LabelSource
import Erdos287.ClassicalDI.SharedShort.Native.MaskedFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedCommonPhase
import Erdos287.ClassicalDI.SharedShort.Native.RelaxedStaticFrequency
import Erdos287.ClassicalDI.SharedShort.Native.RootActiveEnergy
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxIntegral
import Erdos287.ClassicalDI.SharedShort.Native.RootColumnIntegrable
import Erdos287.ClassicalDI.SharedShort.Native.RootColumnIntegral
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
import Erdos287.ClassicalDI.SharedShort.Native.RootBoxEnergy
import Erdos287.ClassicalDI.SharedShort.Native.LabelCompletedBox
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootBoxEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelCompletedBox

namespace Erdos287.ClassicalDI.SharedShort.Native
noncomputable section
open PairPrimeMoment Finset MeasureTheory Set SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order Dispersion.actualDensityLabels retainedAuxiliaryRoots
  Dispersion.actualDensityModulus Dispersion.actualDensityResidue Dispersion.actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedBeyondBVProfileRowIntegrand actualSharedBeyondBVKernelRow
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualShared_root_box_source_cauchy_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (hNs : ∀ k ∈ Ns, k < qF)
    (Ps : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (hPs : ∀ p ∈ Ps,
      p.1.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock ∧
      p.2.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S) (sign : ℤ) (r : ℕ)
    {M T Cmin Cmax w L R : ℝ}
    (Cs : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1 → ℝ)
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hCs : ∀ p ∈ Ps, Cmin ≤ (d : ℝ) * Cs p ∧ (d : ℝ) * Cs p ≤ Cmax)
    (hts : ∀ t ∈ Ts, T ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * T)
    (U : ℝ) (hw : 0 < w) (hL : 0 < L) (hR : 0 < R)
    (row : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ)
    (hrow : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖row l m t‖ ≤ 1)
    (hCmax : 0 < Cmax) (hratio : Cmax ≤ 16 * Cmin) (hU : 0 ≤ U)
    {Bβ Jmax E : ℝ} (hBβ : 0 ≤ Bβ) (hJmax : 0 ≤ Jmax) (hE : 0 ≤ E)
    (hβ : ∀ m ∈ Ms, ‖β (d * m)‖ ≤ Bβ)
    (hJ : ∀ l ∈ Ps, (actualSharedLabelExpandedClassPeriod l.1 l.2 dL dR : ℝ) ≤ Jmax)
    (hsource : ∀ p : ℝ × ℝ, ∀ x y : ℝ, ∀ ξ : ZMod qF,
      (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
        if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
          (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ
            (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
            (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re else 0) ≤ E) :
    ‖(∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
      ∑ a, ∑ b, actualSharedBeyondBVKernelRow hN auxBlock mainBlock S f β Ns Hs ⟨l.1, a⟩ ⟨l.2, b⟩
        d dL dR m t ℓ sign DICutoff.order r M (Cs l) U hw hL hR)‖ ^ 2 ≤
      (U * typeIISharedMellinMass (typeILogWindowSchwartz r hw hL hR) (typeILogWindowSchwartz r hw hL hR)) ^ 2 *
        (Ps.card : ℝ) * Ms.card * Ts.card * N ^ (8 * DITail.omega) *
          (Bβ ^ 2 * Jmax ^ 2 * (3 + 2 * Real.log qF) ^ 2 * E) := by
  apply actualShared_root_box_integral_cauchy_M0 hN auxBlock mainBlock S f hf hAux hWF β Ns Hs qF hNs Ps hPs Ms Ts
    d dL dR ℓ hd hS sign r Cs hM hT hCmin hCs hts U hw hL hR row hrow hCmax hratio hU
    (by positivity)
  intro p x y
  exact actualSharedLabelCompletedEnergy_box_le f mainBlock S β Ns Hs qF Ps Ms Ts d dL dR ℓ sign p x y
    hBβ hJmax hE hβ hJ (hsource p x y)

end
end Erdos287.ClassicalDI.SharedShort.Native
