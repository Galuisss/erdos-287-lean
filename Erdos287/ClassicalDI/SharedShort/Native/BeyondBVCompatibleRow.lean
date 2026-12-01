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
import Erdos287.ClassicalDI.SharedShort.Native.CommonKernelWeights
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
import Erdos287.ClassicalDI.SharedShort.Native.BeyondBVClassInterval
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BeyondBVClassInterval
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.ShortMobiusRows

namespace Erdos287.ClassicalDI.SharedShort.Native

noncomputable section

open PairPrimeMoment Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26 DICutoff.order
  Dispersion.actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  SieveModel.markedCoefficients retainedLabelCarrier fusedSieveCarrier

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

theorem actualSharedBeyondBVClassInterval_compatible_iff
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S m t ℓ k : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (ht : 0 < t) (hS : 0 < S) :
    (k < m ∧ t ∣ m - k ∧ (m - k) / t ∈ Ico S (2 * S) ∧
      (i.1.val.2 * ((m - k) / t), i.1.val.1) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ∧
      (z.1.val.2 * ((m - k) / t), z.1.val.1) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ∧
      ℓ ∣ (m - k) / t) ↔
      ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
        (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t * ℓ] := by
  constructor
  · rintro ⟨hkm, hdvd, hs, hpi, hpz, hℓ⟩
    have hgap : (m : ℤ) - k = (((m - k) / t : ℕ) : ℤ) * t := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd, Int.ofNat_sub hkm.le]
    have hgap' : (m : ℤ) - k = (t : ℤ) * (((m - k) / t : ℕ) : ℤ) := by rw [hgap, mul_comm]
    exact ⟨(actualSharedBeyondBVClassInterval_two_gates hN auxBlock mainBlock i z hi hz ht hS hgap').mp
      ⟨⟨hpi, hpz⟩, hs⟩, (sharedShort_divisor_iff_progression ht hgap).mp hℓ⟩
  · rintro ⟨hinterval, hmod⟩
    have hmodt := hmod.of_dvd (dvd_mul_right t ℓ)
    obtain ⟨hs0, hgap⟩ := actualSharedBeyondBVClassInterval_gap hN mainBlock S m t i z ht hS k hinterval.2 hmodt
    have hgap' : (m : ℤ) - k = (t : ℤ) * (((m - k) / t : ℕ) : ℤ) := by rw [hgap, mul_comm]
    obtain ⟨⟨hpi, hpz⟩, hs⟩ :=
      (actualSharedBeyondBVClassInterval_two_gates hN auxBlock mainBlock i z hi hz ht hS hgap').mpr hinterval
    have hkmZ : (k : ℤ) < m := by
      have hh : (0 : ℤ) < (((m - k) / t : ℕ) : ℤ) * t := mul_pos (by exact_mod_cast hs0) (by exact_mod_cast ht)
      omega
    have hkm : k < m := by exact_mod_cast hkmZ
    exact ⟨hkm, (Nat.modEq_iff_dvd' hkm.le).mp hmodt, hs, hpi, hpz,
      (sharedShort_divisor_iff_progression ht hgap).mpr hmod⟩

theorem actualSharedBeyondBVCompatibleCarrier_eq
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S m t ℓ : ℕ)
    (i z : Dispersion.ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) auxBlock)
    (ht : 0 < t) (hS : 0 < S) (Ns Hs : Finset ℕ) :
    ((Ns ×ˢ Hs).filter (fun p : ℕ × ℕ ↦
      p.1 < m ∧ t ∣ m - p.1 ∧ (m - p.1) / t ∈ Ico S (2 * S) ∧
      (i.1.val.2 * ((m - p.1) / t), i.1.val.1) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ∧
      (z.1.val.2 * ((m - p.1) / t), z.1.val.1) ∈ actualSharedPairCarrier A e N hN auxBlock mainBlock ∧
      ℓ ∣ (m - p.1) / t)) =
      sharedShortCompatibleCarrier
        (Ns.filter (fun k : ℕ ↦
          ((actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
            (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2) ∧ k ≡ m [MOD t]))
        Hs (t * ℓ) m := by
  ext p
  simp only [mem_filter, mem_product, sharedShortCompatibleCarrier]
  rw [actualSharedBeyondBVClassInterval_compatible_iff hN auxBlock mainBlock S m t ℓ p.1 i z hi hz ht hS]
  constructor
  · rintro ⟨⟨hn, hh⟩, hi, hm⟩
    exact ⟨⟨⟨hn, hi, hm.of_dvd (dvd_mul_right t ℓ)⟩, hh⟩, hm⟩
  · rintro ⟨⟨⟨hn, hi, _⟩, hh⟩, hm⟩
    exact ⟨⟨hn, hh⟩, hi, hm⟩

end
end Erdos287.ClassicalDI.SharedShort.Native
