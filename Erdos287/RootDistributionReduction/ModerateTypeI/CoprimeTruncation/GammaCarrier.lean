import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.ScaledRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def gammaBeyondBVIntervalPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc 0 (gammaMainUpper N mainBlock) ×ˢ dyadicSlice (retainedLabelCarrier
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock).filter
      (fun p ↦ p.2 ∈ combinedBVAuxiliaryLabels A e N hN ∧ gammaBeyondBVLower A e N p.2 mainBlock < p.1)

theorem mem_gammaBeyondBVIntervalPairCarrier {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock q aux : ℕ) :
    (q, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock ↔
      q ∈ Ioc (gammaBeyondBVLower A e N aux mainBlock) (gammaMainUpper N mainBlock) ∧
        aux ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock ∧
        aux ∈ combinedBVAuxiliaryLabels A e N hN := by
  classical
  simp only [gammaBeyondBVIntervalPairCarrier, mem_filter, mem_product, mem_Ioc]
  constructor
  · rintro ⟨⟨hq, ha⟩, hg, hlo⟩
    exact ⟨⟨hlo, hq.2⟩, ha, hg⟩
  · rintro ⟨hq, ha, hg⟩
    exact ⟨⟨⟨lt_of_le_of_lt (Nat.zero_le _) hq.1, hq.2⟩, ha⟩, hg, hq.1⟩

theorem gammaBeyondBVIntervalPairCarrier_main {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux q : ℕ)
    (ha : aux ∈ dyadicSlice (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) auxBlock)
    (hg : aux ∈ combinedBVAuxiliaryLabels A e N hN) :
    q ∈ unitPairMainFibre ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)) aux ↔
      (q, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock ∧ Squarefree q := by
  rw [gammaBeyondBVPair_main_interval A e hN auxBlock mainBlock aux q ha hg]
  rw [mem_gammaBeyondBVIntervalPairCarrier]
  tauto

end

end Erdos287.PairPrimeMoment
