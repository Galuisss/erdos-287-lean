import Erdos287.RootDistributionReduction.GammaDispersion.PrimitiveDI.WellFactorable.CommonKernelWeights
import Erdos287.RootDistributionReduction.TypeIISharedShort.BeyondBV.TwoGates

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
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

attribute [local irreducible] sieveDimension M26 DICutoff.order
  actualDensityLabels retainedAuxiliaryRoots preSieveModulus preSieveCutoff
  sieveMarkedCoefficients retainedLabelCarrier fusedSieveCarrier

variable {n : ℕ} {A : IntegerTemplate sieveDimension}
  {e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension} {N : ℝ} {Aux WF : Finset ℕ}

def actualSharedBeyondBVClassInterval (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (mainBlock S m t : ℕ) (i z : ActualDensityRoot A e N Aux WF 1) : ℤ × ℤ :=
  ((m : ℤ) - (t : ℤ) *
    ((min (min (gammaMainUpper N mainBlock / i.1.val.2) (gammaMainUpper N mainBlock / z.1.val.2))
      (2 * S - 1) : ℕ) : ℤ),
    (m : ℤ) - (t : ℤ) *
    ((max (max (typeIISharedBeyondBVLower A e N hN i.1.val.1 mainBlock / i.1.val.2 + 1)
      (typeIISharedBeyondBVLower A e N hN z.1.val.1 mainBlock / z.1.val.2 + 1)) S : ℕ) : ℤ) + 1)

theorem actualSharedBeyondBVClassInterval_two_gates
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1)
    (hi : i.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hz : z.1.val.1 ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    {m k t s S : ℕ} (ht : 0 < t) (hS : 0 < S) (hgap : (m : ℤ) - k = (t : ℤ) * s) :
    (((i.1.val.2 * s, i.1.val.1) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock ∧
      (z.1.val.2 * s, z.1.val.1) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock) ∧
      s ∈ Ico S (2 * S)) ↔
      (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).1 ≤ (k : ℤ) ∧
        (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2 := by
  exact typeIISharedBeyondBVPairCarrier_two_gates A e N hN auxBlock mainBlock i.1.val.1 z.1.val.1 hi hz
    (Nat.pos_of_mul_pos_right (actualDensityLabel_good i.1).2.2.2.1)
    (Nat.pos_of_mul_pos_right (actualDensityLabel_good z.1).2.2.2.1) ht hS hgap

theorem actualSharedBeyondBVClassInterval_gap
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (mainBlock S m t : ℕ)
    (i z : ActualDensityRoot A e N Aux WF 1) (ht : 0 < t) (hS : 0 < S)
    (k : ℕ) (hk : (k : ℤ) < (actualSharedBeyondBVClassInterval hN mainBlock S m t i z).2)
    (hmod : k ≡ m [MOD t]) :
    0 < (m - k) / t ∧ (m : ℤ) - k = (((m - k) / t : ℕ) : ℤ) * t := by
  apply sharedShort_natural_gap_in_interval ht _ hk hmod
  exact lt_of_lt_of_le hS (le_max_right _ S)

end
end Erdos287.PairPrimeMoment
