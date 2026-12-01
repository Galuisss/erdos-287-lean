import Erdos287.RootDistributionReduction.ModerateTypeI.DyadicGeometry

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem gammaDyadicPair_combined_power_upper_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    {auxBlock mainBlock : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock) :
    (combinedBVModulus A e p : ℝ) ≤
      x ^ (2 / (10 : ℝ) ^ 18 + dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hx := (one_lt_of_M26_quarter_le hN).trans_le hNx
  have hx0 : 0 < x := by linarith
  obtain ⟨hq, haux⟩ := mem_product.mp hp
  have hqb := gammaTypeICarrier_bounds hN0 (mem_filter.mp hq).1
  have hab := retainedLabelCarrier_actual_bounds e (one_lt_of_M26_quarter_le hN) (mem_filter.mp haux).1
  have hqpow := (dyadicSlice_power_bounds hx _ hq hqb.1).2.le
  have hapow := (dyadicSlice_power_bounds hx _ haux hab.1).2.le
  have hfixed : (A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤
      x ^ (1 / (10 : ℝ) ^ 18) := (slope_preSieve_tiny_M26 A hD hN _).trans
    (Real.rpow_le_rpow hN0.le hNx (by norm_num))
  have h4 : (4 : ℝ) ≤ x ^ (1 / (10 : ℝ) ^ 18) := by
    apply le_trans _ (Real.rpow_le_rpow hN0.le hNx (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18))
    apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [one_le_log_of_M26_quarter_le hN]
  change ((A.primeSlopes (e (.inl 0)) *
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (p.2 * p.1)) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ = ((A.primeSlopes (e (.inl 0)) : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus) *
        ((p.2 : ℝ) * p.1) := by ring
    _ ≤ x ^ (1 / (10 : ℝ) ^ 18) *
        ((2 * x ^ dyadicLabelExponent x auxBlock) * (2 * x ^ dyadicLabelExponent x mainBlock)) := by gcongr
    _ = 4 * x ^ (1 / (10 : ℝ) ^ 18) * x ^ dyadicLabelExponent x auxBlock * x ^ dyadicLabelExponent x mainBlock := by ring
    _ ≤ x ^ (1 / (10 : ℝ) ^ 18) * x ^ (1 / (10 : ℝ) ^ 18) *
        x ^ dyadicLabelExponent x auxBlock * x ^ dyadicLabelExponent x mainBlock := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      ring

/-- The BV complement of the actual dyadic pairs supplies the source's missing lower endpoint. -/
theorem gammaBeyondBVPair_common_region_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N x : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    {auxBlock mainBlock : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock)
    (hgood : p.2 ∈ combinedBVAuxiliaryLabels A e N hN)
    (hbeyond : p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin) :
    DispersionExponents.CommonRegion (dyadicLabelExponent x auxBlock) (dyadicLabelExponent x mainBlock) := by
  classical
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hx := (one_lt_of_M26_quarter_le hN).trans_le hNx
  have hbounds := gammaDyadicPair_exponent_bounds e hN hNx hp
  have hlarge : N ^ (1 / 2 - WeightedBV.bvMargin) < (combinedBVModulus A e p : ℝ) := by
    apply lt_of_not_ge
    intro hsmall
    exact hbeyond (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp).1).1, hgood⟩, hsmall⟩)
  have hupper := gammaDyadicPair_combined_power_upper_M26 A e hD hN hNx hp
  refine ⟨hbounds.1, hbounds.2.1.trans (by norm_num [sieveDelta]), ?_, hbounds.2.2.2⟩
  by_contra hlow
  change ¬(1 / 2 - dyadicLabelExponent x auxBlock - DispersionExponents.tau ≤
    dyadicLabelExponent x mainBlock) at hlow
  have hsum : 2 / (10 : ℝ) ^ 18 + dyadicLabelExponent x auxBlock + dyadicLabelExponent x mainBlock ≤
      1 / 2 - DispersionExponents.tau + 2 / (10 : ℝ) ^ 18 := by
    have hh := lt_of_not_ge hlow
    linarith only [hh]
  have hbudget : (1 + 2 / (10 : ℝ) ^ 18) *
      (1 / 2 - DispersionExponents.tau + 2 / (10 : ℝ) ^ 18) ≤ 1 / 2 - WeightedBV.bvMargin := by
    norm_num [DispersionExponents.tau, WeightedBV.bvMargin]
  apply (not_le_of_gt hlarge)
  calc
    _ ≤ x ^ (1 / 2 - DispersionExponents.tau + 2 / (10 : ℝ) ^ 18) :=
      hupper.trans (Real.rpow_le_rpow_of_exponent_le hx.le hsum)
    _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (1 / 2 - DispersionExponents.tau + 2 / (10 : ℝ) ^ 18) :=
      Real.rpow_le_rpow (by linarith : 0 ≤ x) hxN (by norm_num [DispersionExponents.tau])
    _ = N ^ ((1 + 2 / (10 : ℝ) ^ 18) * (1 / 2 - DispersionExponents.tau + 2 / (10 : ℝ) ^ 18)) :=
      (Real.rpow_mul hN0.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hbudget

theorem gammaBeyondBVPair_source_region_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L R t primeBlock auxBlock mainBlock : ℕ}
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (hb : primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    {p : ℕ × ℕ} (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock)
    (hgood : p.2 ∈ combinedBVAuxiliaryLabels A e N hN)
    (hbeyond : p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin) :
    DispersionExponents.CommonRegion
      (dyadicLabelExponent (FactorableUpper.dyadicUpper primeBlock) auxBlock)
      (dyadicLabelExponent (FactorableUpper.dyadicUpper primeBlock) mainBlock) := by
  have hx := primeDyadicUpper_bounds_M26 A e hD hN hNL hRN htt hb
  exact gammaBeyondBVPair_common_region_M26 A e hD hN hx.1 hx.2 hp hgood hbeyond

theorem gammaBeyondBVPair_source_sigma_bounds_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {L R t primeBlock auxBlock mainBlock : ℕ}
    (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N) (htt : t ≤ A.primeForm (e (.inl 0)) R)
    (hb : primeBlock ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t))
    {p : ℕ × ℕ} (hp : p ∈ gammaDyadicPairCarrier e N hN auxBlock mainBlock)
    (hgood : p.2 ∈ combinedBVAuxiliaryLabels A e N hN)
    (hbeyond : p ∉ gammaBVPairCarrier A e N hN WeightedBV.bvMargin) :
    7 / 24 < gammaDyadicSigma auxBlock mainBlock primeBlock ∧
      gammaDyadicSigma auxBlock mainBlock primeBlock < 301 / 1000 := by
  have hc := DispersionExponents.common_bounds
    (gammaBeyondBVPair_source_region_M26 A e hD hN hNL hRN htt hb hp hgood hbeyond)
  exact ⟨hc.sigma_lower, hc.sigma_upper⟩

end

end Erdos287.PairPrimeMoment
