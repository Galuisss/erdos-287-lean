import Erdos287.ClassicalDI.SharedShort.Native.RawCarrier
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
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelGates
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelProfile
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelWeights
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedClassSource
import Erdos287.ClassicalDI.SharedShort.Native.ExpandedNativeDictionary
import Erdos287.ClassicalDI.SharedShort.Native.FrozenBaseRoot
import Erdos287.ClassicalDI.SharedShort.Native.GatedClassWeight
import Erdos287.ClassicalDI.SharedShort.Native.GatedPhase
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
import Erdos287.ClassicalDI.SharedShort.Native.BeyondBVCompatibleRow
import Erdos287.ClassicalDI.SharedShort.Native.LabelLevels
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BeyondBVCompatibleRow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelLevels

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 Dispersion.actualDensityLabels retainedAuxiliaryRoots
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelDyadicBand (mainBlock S : ℕ) (l : Dispersion.ActualDensityLabel A e N Aux WF 1) : Prop :=
  2 ^ mainBlock ≤ l.val.2 * (2 * S) ∧ l.val.2 * S < 2 ^ (mainBlock + 1)

theorem actualSharedBeyondBVPair_main_dyadic
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock q aux : ℕ)
    (hp : (q, aux) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock) :
    q ∈ Ico (2 ^ mainBlock) (2 ^ (mainBlock + 1)) := by
  have hI := mem_Ioc.mp ((mem_actualSharedPairCarrier A e N hN auxBlock mainBlock q aux).mp hp).1
  have hmain : actualSharedMainLower N mainBlock ≤ actualSharedCarrierLower A e N hN aux mainBlock := le_rfl
  have hlo : 2 ^ mainBlock - 1 ≤ actualSharedMainLower N mainBlock := le_max_right _ _
  have hhi : actualSharedMainUpper N mainBlock ≤ 2 ^ (mainBlock + 1) - 1 := min_le_right _ _
  have hp0 := Nat.two_pow_pos mainBlock
  have hp1 := Nat.two_pow_pos (mainBlock + 1)
  exact mem_Ico.mpr (by omega)

theorem actualSharedBeyondBVPair_short_band
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock r s aux S : ℕ)
    (hp : (r * s, aux) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock)
    (hs : s ∈ Ico S (2 * S)) :
    2 ^ mainBlock ≤ r * (2 * S) ∧ r * S < 2 ^ (mainBlock + 1) := by
  have hi := mem_Ico.mp (actualSharedBeyondBVPair_main_dyadic hN auxBlock mainBlock (r * s) aux hp)
  exact ⟨hi.1.trans (Nat.mul_le_mul_left r (mem_Ico.mp hs).2.le),
    (Nat.mul_le_mul_left r (mem_Ico.mp hs).1).trans_lt hi.2⟩

theorem actualSharedBeyondBVClassInterval_empty_of_not_band
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S m t : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (ht : 0 < t) (hS : 0 < S) (Ns : Finset ℕ)
    (hband : ¬(actualSharedLabelDyadicBand mainBlock S i.1 ∧ actualSharedLabelDyadicBand mainBlock S z.1)) :
    Ns.filter (fun k : ℕ ↦
      ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
        (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hh := (mem_filter.mp hk).2
  obtain ⟨_, hgap⟩ := actualSharedBeyondBVClassInterval_gap hN mainBlock S m t i z ht hS k hh.1.2 hh.2
  have hgap' : (m : ℤ) - k = (t : ℤ) * (((m - k) / t : ℕ) : ℤ) := by rw [hgap, mul_comm]
  obtain ⟨⟨hpi, hpz⟩, hs⟩ :=
    (actualSharedBeyondBVClassInterval_two_gates hN auxBlock mainBlock i z hi hz ht hS hgap').mpr hh.1
  exact hband ⟨actualSharedBeyondBVPair_short_band hN auxBlock mainBlock i.1.val.2 _ i.1.val.1 S hpi hs,
    actualSharedBeyondBVPair_short_band hN auxBlock mainBlock z.1.val.2 _ z.1.val.1 S hpz hs⟩

end
end Erdos287.ClassicalDI.SharedShort.Native
