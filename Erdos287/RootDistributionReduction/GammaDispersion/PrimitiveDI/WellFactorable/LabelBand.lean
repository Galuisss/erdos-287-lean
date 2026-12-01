import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.BeyondBVCompatibleRow
import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.LabelLevels

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26 actualDensityLabels retainedAuxiliaryRoots
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedLabelDyadicBand (mainBlock S : ℕ) (l : ActualDensityLabel A e N Aux WF 1) : Prop :=
  2 ^ mainBlock ≤ l.val.2 * (2 * S) ∧ l.val.2 * S < 2 ^ (mainBlock + 1)

theorem actualSharedBeyondBVPair_main_dyadic
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock q aux : ℕ)
    (hp : (q, aux) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock) :
    q ∈ Ico (2 ^ mainBlock) (2 ^ (mainBlock + 1)) := by
  have hI := mem_Ioc.mp ((mem_typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock q aux).mp hp).1
  have hmain : gammaMainLower N mainBlock ≤ typeIISharedBeyondBVLower A e N hN aux mainBlock := by
    unfold typeIISharedBeyondBVLower
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hlo : 2 ^ mainBlock - 1 ≤ gammaMainLower N mainBlock := le_max_right _ _
  have hhi : gammaMainUpper N mainBlock ≤ 2 ^ (mainBlock + 1) - 1 := min_le_right _ _
  have hp0 := Nat.two_pow_pos mainBlock
  have hp1 := Nat.two_pow_pos (mainBlock + 1)
  exact mem_Ico.mpr (by omega)

theorem actualSharedBeyondBVPair_short_band
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock r s aux S : ℕ)
    (hp : (r * s, aux) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock)
    (hs : s ∈ Ico S (2 * S)) :
    2 ^ mainBlock ≤ r * (2 * S) ∧ r * S < 2 ^ (mainBlock + 1) := by
  have hi := mem_Ico.mp (actualSharedBeyondBVPair_main_dyadic hN auxBlock mainBlock (r * s) aux hp)
  exact ⟨hi.1.trans (Nat.mul_le_mul_left r (mem_Ico.mp hs).2.le),
    (Nat.mul_le_mul_left r (mem_Ico.mp hs).1).trans_lt hi.2⟩

theorem actualSharedBeyondBVClassInterval_empty_of_not_band
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock S m t : ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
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
end Erdos287.PairPrimeMoment
