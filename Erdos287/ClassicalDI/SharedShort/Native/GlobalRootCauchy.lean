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
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.GlobalFiniteCauchy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootActiveEnergy

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order Dispersion.actualDensityLabels retainedAuxiliaryRoots
  SieveModel.markedCoefficients retainedLabelCarrier Dispersion.actualDensityWeight actualSharedBeyondBVCompletedCore
  actualSharedLabelCompletedEnergy

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedCompletedRootColumn
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S : ℕ)
    (f g : ArithmeticFunction ℂ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1) (d : ℕ) (dL dR m t ℓ : ℕ+)
    (sign : ℤ) (r : ℕ) (M T Cmin Cmax C : ℝ) {w L R : ℝ}
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) : ℂ :=
  ∑ a, ∑ b, (Dispersion.actualDensityWeight hN f ⟨l, a⟩ * star (Dispersion.actualDensityWeight hN g ⟨z, b⟩)) *
    actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ sign r M T Cmin Cmax C
      hw hL hR p x y

theorem actualShared_completed_root_box_cauchy_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (Ps : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (hPs : ∀ p ∈ Ps,
      p.1.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock ∧
      p.2.val.1 ∈ dyadicSlice (retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (hd : 0 < d) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax w L R : ℝ}
    (Cs : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1 → ℝ)
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hCs : ∀ p ∈ Ps, Cmin ≤ (d : ℝ) * Cs p ∧ (d : ℝ) * Cs p ≤ Cmax)
    (hts : ∀ t ∈ Ts, T ≤ |(t : ℝ)| ∧ |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ)
    (row : (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) → ℕ+ → ℕ+ → ℂ)
    (hrow : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ‖row l m t‖ ≤ 1) :
    ‖∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts, row l m t *
      actualSharedCompletedRootColumn hN mainBlock S f g β Ns Hs qF l.1 l.2 d dL dR m t ℓ
        sign r M T Cmin Cmax (Cs l) hw hL hR p x y‖ ^ 2 ≤
      (Ps.card : ℝ) * Ms.card * Ts.card * N ^ (8 * DITail.omega) *
        ∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
          if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel g mainBlock S l.2 then
            actualSharedLabelCompletedEnergy β Ns Hs qF l.1 l.2 d dL dR m t ℓ sign p x y else 0 := by
  apply sharedShort_triple_finite_cauchy Ps Ms Ts row _ _ (Real.rpow_nonneg (Threshold.pos_of_quarter_le hN).le _) hrow
  intro l hl m hm t ht
  exact actualShared_label_active_core_energy_M0 hN auxBlock mainBlock S f g hf hg hAux hWF β Ns Hs qF l.1 l.2
    (hPs l hl).1 (hPs l hl).2 d dL dR m t ℓ hd t.pos ℓ.pos hS sign r hM hT hCmin
    (hCs l hl).1 (hCs l hl).2 (hts t ht).1 (hts t ht).2 hw hL hR p x y

end
end Erdos287.ClassicalDI.SharedShort.Native
