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
import Erdos287.ClassicalDI.SharedShort.Native.RootCompletedEnergy
import Erdos287.ClassicalDI.SharedShort.Native.CommonCompletedBand
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.RootCompletedEnergy
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonCompletedBand

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical SchwartzMap FourierTransform

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order Dispersion.actualDensityLabels retainedAuxiliaryRoots
  SieveModel.markedCoefficients retainedLabelCarrier Dispersion.actualDensityWeight actualSharedBeyondBVCompletedCore

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedActiveLabel (f : ArithmeticFunction ℂ) (mainBlock S : ℕ)
    (l : Dispersion.ActualDensityLabel A e N Aux WF 1) : Prop := f l.val.2 ≠ 0 ∧ actualSharedLabelDyadicBand mainBlock S l

theorem actualShared_label_active_core_energy_M0
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S : ℕ)
    (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hAux : Aux ⊆ retainedLabelCarrier (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support)
    (hWF : WF ⊆ typeIWFCarrier N)
    (β : ℕ → ℂ) (Ns Hs : Finset ℕ) (qF : ℕ) [NeZero qF]
    (l z : Dispersion.ActualDensityLabel A e N Aux WF 1)
    (hl : l.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (hz : z.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (d dL dR m t ℓ : ℕ) [NeZero dL] [NeZero dR] [NeZero m]
    (hd : 0 < d) (ht : 0 < t) (hℓ : 0 < ℓ) (hS : 0 < S)
    (sign : ℤ) (r : ℕ) {M T Cmin Cmax C w L R : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hCmin : 0 < Cmin)
    (hC : Cmin ≤ (d : ℝ) * C) (hCC : (d : ℝ) * C ≤ Cmax)
    (htT : T ≤ |(t : ℝ)|) (htt : |(t : ℝ)| ≤ 2 * T)
    (hw : 0 < w) (hL : 0 < L) (hR : 0 < R) (p : ℝ × ℝ) (x y : ℝ) :
    ‖∑ a, ∑ b, (Dispersion.actualDensityWeight hN f ⟨l, a⟩ * star (Dispersion.actualDensityWeight hN g ⟨z, b⟩)) *
      actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ sign r M T Cmin Cmax C
        hw hL hR p x y‖ ^ 2 ≤
      N ^ (8 * DITail.omega) *
        (if actualSharedActiveLabel f mainBlock S l ∧ actualSharedActiveLabel g mainBlock S z then
          actualSharedLabelCompletedEnergy β Ns Hs qF l z d dL dR m t ℓ sign p x y else 0) := by
  by_cases hfl : f l.val.2 = 0
  · have hwf (a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1}) : Dispersion.actualDensityWeight hN f ⟨l, a⟩ = 0 := by
      by_contra he
      exact (actualSharedWeight_main_nonzero hN f ⟨l, a⟩ he) hfl
    have hbad : ¬(actualSharedActiveLabel f mainBlock S l ∧ actualSharedActiveLabel g mainBlock S z) :=
      fun hh ↦ hh.1.1 hfl
    simp only [hwf, zero_mul, mul_zero, sum_const_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      ite_eq_right hbad, le_refl]
  by_cases hgz : g z.val.2 = 0
  · have hwg (b : {b : ℕ // b ∈ retainedAuxiliaryRoots A e z.val.1}) : Dispersion.actualDensityWeight hN g ⟨z, b⟩ = 0 := by
      by_contra he
      exact (actualSharedWeight_main_nonzero hN g ⟨z, b⟩ he) hgz
    have hbad : ¬(actualSharedActiveLabel f mainBlock S l ∧ actualSharedActiveLabel g mainBlock S z) :=
      fun hh ↦ hh.2.1 hgz
    simp only [hwg, star_zero, zero_mul, mul_zero, sum_const_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      ite_eq_right hbad, le_refl]
  by_cases hband : actualSharedLabelDyadicBand mainBlock S l ∧ actualSharedLabelDyadicBand mainBlock S z
  · have hgood : actualSharedActiveLabel f mainBlock S l ∧ actualSharedActiveLabel g mainBlock S z :=
      ⟨⟨hfl, hband.1⟩, hgz, hband.2⟩
    rw [ite_eq_left hgood]
    exact actualShared_label_completed_core_energy_M0 hN mainBlock S f g hf hg hAux hWF β Ns Hs qF l z
      d dL dR m t ℓ hd ht hℓ sign r hM hT hCmin hC hCC htT htt hw hL hR p x y
  · have hzero (a : {a : ℕ // a ∈ retainedAuxiliaryRoots A e l.val.1})
        (b : {b : ℕ // b ∈ retainedAuxiliaryRoots A e z.val.1}) :
        actualSharedBeyondBVCompletedCore hN mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩ d dL dR m t ℓ sign r M T Cmin Cmax C
          hw hL hR p x y = 0 :=
      actualSharedBeyondBVCompletedCore_zero_of_not_band hN auxBlock mainBlock S β Ns Hs qF ⟨l, a⟩ ⟨z, b⟩ hl hz
        d dL dR m t ℓ ht hS sign r M T Cmin Cmax C hw hL hR p x y hband
    have hbad : ¬(actualSharedActiveLabel f mainBlock S l ∧ actualSharedActiveLabel g mainBlock S z) :=
      fun hh ↦ hband ⟨hh.1.2, hh.2.2⟩
    simp only [hzero, mul_zero, sum_const_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      ite_eq_right hbad, le_refl]

end
end Erdos287.ClassicalDI.SharedShort.Native
