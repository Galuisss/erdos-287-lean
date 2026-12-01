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
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.FiniteWeightedBox
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootActiveEnergy

namespace Erdos287.ClassicalDI.SharedShort.Native
noncomputable section
open PairPrimeMoment Finset
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  actualSharedLabelSquaredSource actualSharedLabelExpandedClassPeriod actualSharedIntegerMain
variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedLabelCompletedEnergy_box_le
    (f : ArithmeticFunction ℂ) (mainBlock S : ℕ) (β : ℕ → ℂ) (Ns Hs : Finset ℕ)
    (qF : ℕ) [NeZero qF]
    (Ps : Finset (Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1))
    (Ms Ts : Finset ℕ+) (d : ℕ) (dL dR ℓ : ℕ+) (sign : ℤ) (p : ℝ × ℝ) (x y : ℝ)
    {Bβ Jmax E : ℝ} (hBβ : 0 ≤ Bβ) (hJmax : 0 ≤ Jmax) (hE : 0 ≤ E)
    (hβ : ∀ m ∈ Ms, ‖β (d * m)‖ ≤ Bβ)
    (hJ : ∀ l ∈ Ps, (actualSharedLabelExpandedClassPeriod l.1 l.2 dL dR : ℝ) ≤ Jmax)
    (hsource : ∀ ξ : ZMod qF,
      (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
        if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
          (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ
            (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
            (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re else 0) ≤ E) :
    (∑ l ∈ Ps, ∑ m ∈ Ms, ∑ t ∈ Ts,
      if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
        actualSharedLabelCompletedEnergy β Ns Hs qF l.1 l.2 d dL dR m t ℓ sign p x y else 0) ≤
      Bβ ^ 2 * Jmax ^ 2 * (3 + 2 * Real.log qF) ^ 2 * E := by
  let F (l : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) (m t : ℕ+) (ξ : ZMod qF) : ℝ :=
    if actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2 then
      (actualSharedLabelSquaredSource Ns Hs l.1 l.2 dL dR m t ℓ
        (sharedShortIntervalTwist qF ξ (fun k : ℕ ↦ star (β (d * k))))
        (-2 * Real.pi * p.2) ((sign : ℝ) * x) (x * y) (sign * actualSharedIntegerMain A e * t)).re else 0
  let c (l : Dispersion.ActualDensityLabel A e N Aux WF 1 × Dispersion.ActualDensityLabel A e N Aux WF 1) (m : ℕ+) (t : ℕ+) : ℝ := ‖β (d * m)‖ ^ 2 * (actualSharedLabelExpandedClassPeriod l.1 l.2 dL dR : ℝ) ^ 2
  have hlog : 0 ≤ 3 + 2 * Real.log qF := by
    have hq : (1 : ℝ) ≤ qF := by exact_mod_cast NeZero.pos qF
    have hh := Real.log_nonneg hq
    linarith only [hh]
  have hF : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, ∀ ξ ∈ (univ : Finset (ZMod qF)), 0 ≤ F l m t ξ := by
    intro l hl m hm t ht ξ hξ
    dsimp only [F]
    split_ifs
    · exact actualSharedLabelSquaredSource_re_nonneg Ns Hs l.1 l.2 dL dR m t ℓ t.pos ℓ.pos _ _ _ _ _
    · exact le_rfl
  have hc : ∀ l ∈ Ps, ∀ m ∈ Ms, ∀ t ∈ Ts, c l m t ≤ Bβ ^ 2 * Jmax ^ 2 := by
    intro l hl m hm t ht
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hβ m hm) 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hJ l hl) 2) (sq_nonneg _) (sq_nonneg _)
  have he := sharedShort_triple_weighted_box_le Ps Ms Ts univ (fun ξ : ZMod qF ↦ intervalFrequencyEnvelope qF (-ξ)) c F
    (mul_nonneg (sq_nonneg Bβ) (sq_nonneg Jmax)) hlog hE (fun ξ hξ ↦ intervalFrequencyEnvelope_nonneg _)
    neg_intervalFrequencyEnvelope_l1 hc hF (fun ξ hξ ↦ hsource ξ)
  apply le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro t ht
  by_cases ha : actualSharedActiveLabel f mainBlock S l.1 ∧ actualSharedActiveLabel f mainBlock S l.2
  · simp only [F, c, ite_eq_left ha, actualSharedLabelCompletedEnergy]
  · simp only [F, c, ite_eq_right ha, mul_zero, sum_const_zero]

end
end Erdos287.ClassicalDI.SharedShort.Native
