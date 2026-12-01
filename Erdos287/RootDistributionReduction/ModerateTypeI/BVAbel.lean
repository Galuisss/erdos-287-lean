import Erdos287.RootDistributionReduction.ModerateTypeI.BVPayment

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 gammaUnitPrefixOnPairs gammaLargeCoefficient

def gammaAllPairCarrier {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : Finset (ℕ × ℕ) :=
  gammaTypeICarrier N ×ˢ retainedLabelCarrier
    (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support

theorem gammaBVPairCarrier_subset_all {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) :
    gammaBVPairCarrier A e N hN d ⊆ gammaAllPairCarrier e N hN := by
  classical
  intro p hp
  have hh := gammaBVPairCarrier_data A e N hN d hp
  exact mem_product.mpr ⟨hh.1, (mem_filter.mp hh.2.1).1⟩

def canonicalGammaBVPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) (L R t : ℕ) : ℂ :=
  gammaUnitPrefixOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
    (gammaBVPairCarrier A e N hN d) (A.primeForm (e (.inl 0)) L) t

def canonicalGammaBeyondBVPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) (L R t : ℕ) : ℂ := by
  classical
  exact gammaUnitPrefixOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
    ((gammaAllPairCarrier e N hN).filter (fun p ↦ p ∉ gammaBVPairCarrier A e N hN d))
    (A.primeForm (e (.inl 0)) L) t

theorem canonicalGammaLargeUnitPrimeError_split_BV {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (d : ℝ) (L R t : ℕ) :
    canonicalGammaLargeUnitPrimeError A e N hN L R t =
      canonicalGammaBVPrimeError A e N hN d L R t + canonicalGammaBeyondBVPrimeError A e N hN d L R t := by
  classical
  have hall : canonicalGammaLargeUnitPrimeError A e N hN L R t =
      gammaUnitPrefixOnPairs A e N hN (gammaLargeCoefficient A e N hN L R)
        (gammaAllPairCarrier e N hN) (A.primeForm (e (.inl 0)) L) t := by
    rw [canonicalGammaLargeUnitPrimeError_eq_fixed_carrier, gammaLargeCoefficient_sum_restrict]
    unfold gammaUnitPrefixOnPairs gammaAllPairCarrier
    rw [squarefree_gammaLargeCoefficient, sum_product]
    simp_rw [canonicalRetainedUnitPrefixError_full_labels A e N hN, mul_sum]
  have hfilter : (gammaAllPairCarrier e N hN).filter (fun p ↦ p ∈ gammaBVPairCarrier A e N hN d) =
      gammaBVPairCarrier A e N hN d := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right, fun hp ↦ ⟨gammaBVPairCarrier_subset_all A e N hN d hp, hp⟩⟩
  rw [hall]
  unfold canonicalGammaBVPrimeError canonicalGammaBeyondBVPrimeError
  unfold gammaUnitPrefixOnPairs
  have hs := sum_filter_add_sum_filter_not (gammaAllPairCarrier e N hN)
    (fun p ↦ p ∈ gammaBVPairCarrier A e N hN d)
    (fun p ↦ squarefreeArithmeticFactor (gammaLargeCoefficient A e N hN L R) p.1 *
      (actualCanonicalUnitRootWindow A e N hN p.1 p.2 (A.primeForm (e (.inl 0)) L) t : ℂ))
  rw [hfilter] at hs
  exact hs.symm

theorem canonicalGammaBVPrimeError_Abel_pair_budget_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℝ}
    (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaBVPrimeError A e N hN d L R)‖ ≤
        (1 / 1000000 : ℝ) * pairReference A N L R := by
  have hN0 := pos_of_M26_quarter_le hN
  have hstart : N ≤ (A.primeForm (e (.inl 0)) L : ℝ) :=
    hNL.trans (by exact_mod_cast (primeForm_gt_variable A (e (.inl 0)) L).le)
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  have hbound : ‖finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
      (canonicalGammaBVPrimeError A e N hN d L R)‖ ≤ N ^ (1 - d / 16) := by
    apply finiteAbelTransform_norm_le _ _ hform
      ((one_le_log_of_M26_quarter_le hN).trans (Real.log_le_log hN0 hstart)) _ _
    intro t ht
    have hh := mem_Icc.mp ht
    have htN : (t : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) :=
      (show (t : ℝ) ≤ A.primeForm (e (.inl 0)) R by exact_mod_cast hh.2).trans
        (primeForm_endpoint_bounds_M26 A hD hN _ hRN)
    exact gammaUnitPrefixOnPairs_BV_M26 A e hN L R hd hd'
      (gammaBVPairCarrier A e N hN d) (fun _ hp ↦ hp) _ t hstart hh.1 htN
  exact hbound.trans (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow (by
    dsimp [WeightedBV.bvMargin] at hd
    linarith only [hd] : (1 - d / 16 : ℝ) + 1 / (10 : ℝ) ^ 18 ≤ 1))

theorem retainedFullSignedRemainder_beyondBV_error_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d : ℝ}
    (hd : WeightedBV.bvMargin ≤ d) (hd' : d ≤ 1 / 1000) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖retainedFullSignedRemainder A e N hN L R
        (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaBeyondBVPrimeError A e N hN d L R)‖ ≤
          (5 / 1000000 : ℝ) * pairReference A N L R := by
  have h := retainedFullSignedRemainder_gamma_large_error_M26 A e hD hN L R hNL hLR hRN hwindow
  have hbv := canonicalGammaBVPrimeError_Abel_pair_budget_M26 A e hD hN hd hd' L R hNL hLR hRN hwindow
  have he : canonicalGammaLargeUnitPrimeError A e N hN L R =
      canonicalGammaBVPrimeError A e N hN d L R + canonicalGammaBeyondBVPrimeError A e N hN d L R :=
    funext (canonicalGammaLargeUnitPrimeError_split_BV A e N hN d L R)
  rw [he, map_add] at h
  have halg (a b c : ℂ) : a - c = (a - (b + c)) + b := by abel
  rw [halg _ (finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (canonicalGammaBVPrimeError A e N hN d L R))]
  exact (norm_add_le _ _).trans ((add_le_add h hbv).trans_eq (by ring))

end

end Erdos287.PairPrimeMoment
