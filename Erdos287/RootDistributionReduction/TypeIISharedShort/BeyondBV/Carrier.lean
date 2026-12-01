import Erdos287.RootDistributionReduction.ModerateTypeI.CarrierMajorant.Intervals

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients
open scoped Classical

attribute [local irreducible] sieveDimension M26

def typeIISharedBeyondBVLower {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (aux mainBlock : ℕ) : ℕ :=
  if aux ∈ combinedBVAuxiliaryLabels A e N hN then gammaBeyondBVLower A e N aux mainBlock
    else gammaMainLower N mainBlock

def typeIISharedBeyondBVPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 (gammaMainUpper N mainBlock) ×ˢ dyadicSlice (retainedLabelCarrier
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock).filter
      (fun p ↦ typeIISharedBeyondBVLower A e N hN p.2 mainBlock < p.1)

theorem mem_typeIISharedBeyondBVPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock q aux : ℕ) :
    (q, aux) ∈ typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock ↔
      q ∈ Ioc (typeIISharedBeyondBVLower A e N hN aux mainBlock) (gammaMainUpper N mainBlock) ∧
        aux ∈ dyadicSlice (retainedLabelCarrier
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock := by
  simp only [typeIISharedBeyondBVPairCarrier, mem_filter, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨hq, ha⟩, hlo⟩
    exact ⟨⟨hlo, hq.2⟩, ha⟩
  · rintro ⟨hq, ha⟩
    exact ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hq.1, hq.2⟩, ha⟩, hq.1⟩

theorem typeIISharedBeyondBVPairCarrier_squarefree {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (auxBlock mainBlock : ℕ) :
    (typeIISharedBeyondBVPairCarrier A e N hN auxBlock mainBlock).filter (fun p ↦ Squarefree p.1) =
      (gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin) := by
  ext ⟨q, aux⟩
  rw [mem_filter, mem_typeIISharedBeyondBVPairCarrier]
  by_cases ha : aux ∈ dyadicSlice (retainedLabelCarrier
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock
  · simp only [ha, and_true]
    by_cases hg : aux ∈ combinedBVAuxiliaryLabels A e N hN
    · rw [typeIISharedBeyondBVLower, if_pos hg]
      simpa only [mem_unitPairMainFibre] using
        (gammaBeyondBVPair_main_interval A e hN auxBlock mainBlock aux q ha hg).symm
    · simp only [typeIISharedBeyondBVLower, if_neg hg]
      have hnot : (q, aux) ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin := by
        simp only [gammaBVPairCarrier, mem_filter, mem_product, hg, and_false, false_and, not_false_eq_true]
      simp only [mem_filter, hnot, and_true, gammaDyadicPairCarrier, mem_product, ha, not_false_eq_true, and_true]
      exact (gammaTypeICarrier_dyadic_mem_iff N mainBlock q).symm
  · simp only [ha, and_false, false_and, mem_filter, gammaDyadicPairCarrier, mem_product]

end
end Erdos287.PairPrimeMoment
