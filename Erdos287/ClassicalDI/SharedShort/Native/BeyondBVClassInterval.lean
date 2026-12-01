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
import Erdos287.ClassicalDI.SharedShort.Native.ActualLevels
import Erdos287.ClassicalDI.SharedShort.Native.ActualReduced
import Erdos287.ClassicalDI.SharedShort.Native.ActualScaledResidue
import Erdos287.ClassicalDI.SharedShort.Native.ActualSquare
import Erdos287.ClassicalDI.SharedShort.Native.ActualUnitGates
import Erdos287.ClassicalDI.SharedShort.Native.ActualZeroPhase
import Erdos287.ClassicalDI.SharedShort.Native.BaseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.BaseGatedPhase
import Erdos287.ClassicalDI.SharedShort.Native.CommonFrequency
import Erdos287.ClassicalDI.SharedShort.Native.CommonInverseCompatibility
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelGates
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelProfile
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootAux
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootClasses
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootData
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootMain
import Erdos287.ClassicalDI.SharedShort.Native.DilationRootPhase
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
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelWeights
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelWeights
import Erdos287.RootDistributionReduction.TypeIISharedShort.BeyondBV.TwoGates

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

theorem sharedShort_natural_gap_in_interval {m n t lo : ℕ} (ht : 0 < t) (hlo : 0 < lo)
    (hn : (n : ℤ) < (m : ℤ) - (t : ℤ) * lo + 1) (hmod : n ≡ m [MOD t]) :
    0 < (m - n) / t ∧ (m : ℤ) - n = (((m - n) / t : ℕ) : ℤ) * t := by
  have hprod : (1 : ℤ) ≤ (t : ℤ) * lo := by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos ht hlo)
  have hnmZ : (n : ℤ) < m := by omega
  have hnm : n < m := by exact_mod_cast hnmZ
  have hdvd : t ∣ m - n := (Nat.modEq_iff_dvd' hnm.le).mp hmod
  refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hnm) hdvd) ht, ?_⟩
  calc
    (m : ℤ) - n = ((m - n : ℕ) : ℤ) := (Int.ofNat_sub hnm.le).symm
    _ = ((((m - n) / t) * t : ℕ) : ℤ) := congrArg (fun k : ℕ ↦ (k : ℤ)) (Nat.div_mul_cancel hdvd).symm
    _ = _ := by push_cast; rfl

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedBeyondBVClassInterval (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (mainBlock S m t : ℕ) (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) : ℤ × ℤ :=
  ((m : ℤ) - (t : ℤ) *
    ((min (min (actualSharedMainUpper N mainBlock / i.1.val.2) (actualSharedMainUpper N mainBlock / z.1.val.2))
      (2 * S - 1) : ℕ) : ℤ),
    (m : ℤ) - (t : ℤ) *
    ((max (max (actualSharedCarrierLower A e N hN i.1.val.1 mainBlock / i.1.val.2 + 1)
      (actualSharedCarrierLower A e N hN z.1.val.1 mainBlock / z.1.val.2 + 1)) S : ℕ) : ℤ) + 1)

theorem actualSharedBeyondBVClassInterval_two_gates
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    {m k t s S : ℕ} (ht : 0 < t) (hS : 0 < S) (hgap : (m : ℤ) - k = (t : ℤ) * s) :
    (((i.1.val.2 * s, i.1.val.1) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ∧
      (z.1.val.2 * s, z.1.val.1) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock) ∧
      s ∈ Ico S (2 * S)) ↔
      (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
        (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2 := by
  exact actualSharedPairCarrier_two_gates A e N hN auxBlock mainBlock i.1.val.1 z.1.val.1 hi hz
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good i.1).2.2.2.1)
    (Nat.pos_of_mul_pos_right (Dispersion.actualDensityLabel_good z.1).2.2.2.1) ht hS hgap

theorem actualSharedBeyondBVClassInterval_gap
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S m t : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1) (ht : 0 < t) (hS : 0 < S)
    (k : ℕ) (hk : (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2)
    (hmod : k ≡ m [MOD t]) :
    0 < (m - k) / t ∧ (m : ℤ) - k = (((m - k) / t : ℕ) : ℤ) * t := by
  apply sharedShort_natural_gap_in_interval ht _ hk hmod
  exact lt_of_lt_of_le hS (le_max_right _ S)

end
end Erdos287.ClassicalDI.SharedShort.Native
