import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.SupportedCarrier
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.GammaFamily

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 gammaBeyondBVSupportedPairCarrier gammaBeyondBVAuxCarrier

 theorem gammaBeyondBVSupportedPair_mem_iff {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock q aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock) :
    (q, aux) ∈ gammaBeyondBVSupportedPairCarrier A e N hN auxBlock mainBlock ↔
      gammaBeyondBVLower A e N aux mainBlock < q ∧ q ≤ gammaMainUpper N mainBlock := by
  have hd := gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha
  simp only [gammaBeyondBVSupportedPairCarrier, mem_filter, mem_gammaBeyondBVIntervalPairCarrier,
    mem_Ioc, hd.1, hd.2, ha, and_true]

 theorem gammaBeyondBVSupported_aux_sum {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock q : ℕ) (F : ℕ → ℂ) :
    (∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      if (q, aux) ∈ gammaBeyondBVSupportedPairCarrier A e N hN auxBlock mainBlock then F aux else 0) =
      ∑ aux : TypeIFirstGammaAux A e N hN auxBlock mainBlock,
        if gammaBeyondBVLower A e N aux.val mainBlock < q ∧ q ≤ gammaMainUpper N mainBlock then F aux.val else 0 := by
  classical
  rw [sum_coe_sort (gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock)
    (fun aux : ℕ ↦ if gammaBeyondBVLower A e N aux mainBlock < q ∧ q ≤ gammaMainUpper N mainBlock then F aux else 0)]
  have hs : gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock ⊆
      retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support := by
    intro aux ha
    exact (mem_filter.mp (gammaBeyondBVAuxCarrier_data A e N hN auxBlock mainBlock aux ha).1).1
  calc
    _ = ∑ aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock,
        if (q, aux) ∈ gammaBeyondBVSupportedPairCarrier A e N hN auxBlock mainBlock then F aux else 0 := by
      symm
      apply sum_subset hs
      intro aux ha hn
      apply ite_eq_right
      intro hp
      unfold gammaBeyondBVSupportedPairCarrier at hp
      exact hn (mem_filter.mp hp).2
    _ = _ := by
      apply sum_congr rfl
      intro aux ha
      simp only [gammaBeyondBVSupportedPair_mem_iff A e N hN auxBlock mainBlock q aux ha]

 theorem gammaBeyondBVAux_interval_nonempty {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (auxBlock mainBlock aux : ℕ) (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock) :
    gammaBeyondBVLower A e N aux mainBlock < gammaMainUpper N mainBlock := by
  unfold gammaBeyondBVAuxCarrier at ha
  have hh := mem_filter.mp ha
  obtain ⟨p, hp, he⟩ := mem_image.mp hh.1
  have hg : (p.1, aux) ∈ gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock := by
    have ho : p ∈ (((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
        (fun p ↦ p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin)).filter
        (fun p ↦ p.2 ∈ combinedBVAuxiliaryLabels A e N hN)) := mem_filter.mpr ⟨hp, he.symm ▸ hh.2⟩
    rw [gammaBeyondBVPair_good_eq_interval_squarefree] at ho
    have hePair : p = (p.1, aux) := Prod.ext rfl he
    exact hePair ▸ (mem_filter.mp ho).1
  have hi := (mem_gammaBeyondBVIntervalPairCarrier A e N hN auxBlock mainBlock p.1 aux).mp hg
  exact (mem_Ioc.mp hi.1).1.trans_le (mem_Ioc.mp hi.1).2

 theorem gammaBeyondBVAux_common_region_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) (auxBlock mainBlock aux : ℕ)
    (ha : aux ∈ gammaBeyondBVAuxCarrier A e N hN auxBlock mainBlock) :
    DispersionExponents.CommonRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) := by
  unfold gammaBeyondBVAuxCarrier at ha
  have hh := mem_filter.mp ha
  obtain ⟨p, hp, he⟩ := mem_image.mp hh.1
  exact gammaBeyondBVPair_common_region_M26 A e hD hN hNx hxN (mem_filter.mp hp).1
    (he.symm ▸ hh.2) (mem_filter.mp hp).2

end

end Erdos287.PairPrimeMoment
