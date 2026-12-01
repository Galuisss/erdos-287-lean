import Erdos287.RootDistributionReduction.ModerateTypeI.BeyondBVRegion

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

theorem sum_dyadicPair_eq {K : Type*} [AddCommMonoid K] (S T : Finset ℕ) (F : ℕ × ℕ → K) :
    (∑ p ∈ S ×ˢ T, F p) = ∑ b ∈ dyadicSlices S, ∑ c ∈ dyadicSlices T,
      ∑ p ∈ dyadicSlice S b ×ˢ dyadicSlice T c, F p := by
  classical
  rw [sum_product, sum_dyadicSlice_eq S]
  apply sum_congr rfl
  intro b hb
  simp_rw [sum_dyadicSlice_eq T]
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [sum_product]

attribute [local irreducible] sieveDimension M26 actualUnitRootHBBox

theorem canonicalGammaBeyondBVPrimeError_dyadic_labels {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) (L R t : ℕ) :
    canonicalGammaBeyondBVPrimeError A e N hN d L R t =
      ∑ mainBlock ∈ dyadicSlices (gammaTypeICarrier N),
        ∑ auxBlock ∈ dyadicSlices (retainedLabelCarrier
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support),
          gammaUnitPrefixOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
            ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
              (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d)) (A.primeForm (e (.inl 0)) L) t := by
  classical
  unfold canonicalGammaBeyondBVPrimeError gammaUnitPrefixOnPairs gammaAllPairCarrier gammaDyadicPairCarrier
  simp only [sum_filter]
  exact sum_dyadicPair_eq _ _ _

/-- The literal BV complement uses the source parameter on each actual three-scale block. -/
theorem canonicalGammaBeyondBVPrimeError_source_HB {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) (L R t : ℕ) :
    canonicalGammaBeyondBVPrimeError A e N hN d L R t =
      ∑ mainBlock ∈ dyadicSlices (gammaTypeICarrier N),
        ∑ auxBlock ∈ dyadicSlices (retainedLabelCarrier
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support),
          ∑ block ∈ dyadicSlices (Ioc (A.primeForm (e (.inl 0)) L) t),
            (4 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 1,
              gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
                ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
                  (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d))
                (gammaDyadicSigma auxBlock mainBlock block) block 1 box (A.primeForm (e (.inl 0)) L) t) -
            6 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 2,
              gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
                ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
                  (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d))
                (gammaDyadicSigma auxBlock mainBlock block) block 2 box (A.primeForm (e (.inl 0)) L) t) +
            4 * (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 3,
              gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
                ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
                  (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d))
                (gammaDyadicSigma auxBlock mainBlock block) block 3 box (A.primeForm (e (.inl 0)) L) t) -
            (∑ box ∈ activeFactorBoxes (Ioc (A.primeForm (e (.inl 0)) L) t) block 4,
              gammaUnitHBBoxOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
                ((gammaDyadicPairCarrier e N hN auxBlock mainBlock).filter
                  (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d))
                (gammaDyadicSigma auxBlock mainBlock block) block 4 box (A.primeForm (e (.inl 0)) L) t)) := by
  classical
  rw [canonicalGammaBeyondBVPrimeError_dyadic_labels]
  apply sum_congr rfl
  intro mainBlock hmainBlock
  apply sum_congr rfl
  intro auxBlock hauxBlock
  exact gammaUnitPrefixOnPairs_HB A e N hN _ _ (gammaDyadicSigma auxBlock mainBlock) _ t

end

end Erdos287.PairPrimeMoment
