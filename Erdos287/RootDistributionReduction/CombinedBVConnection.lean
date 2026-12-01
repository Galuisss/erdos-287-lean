import Erdos287.RootDistributionReduction.CanonicalSignedCenter
import Erdos287.RootDistributionReduction.CombinedBVNormalized

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper

theorem finiteAbelTransform_congr_on_Icc (L R : ℕ) (hLR : L ≤ R) (F G : ℕ → ℂ)
    (hFG : ∀ t ∈ Icc L R, F t = G t) : finiteAbelTransform L R F = finiteAbelTransform L R G := by
  simp only [finiteAbelTransform, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hFG R (mem_Icc.mpr ⟨hLR, le_rfl⟩)]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [hFG t (mem_Icc.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.le⟩)]

theorem finite_threshold_split (S : Finset ℕ) (K : ℕ) (w : ℕ → ℂ) :
    (∑ q ∈ S, w q) = (∑ q ∈ S.filter (fun q ↦ q ≤ K), w q) +
      ∑ q ∈ S.filter (fun q ↦ K < q), w q := by
  classical
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  by_cases h : q ≤ K
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]

attribute [local irreducible] sieveDimension M26

def canonicalGammaSmallPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrefixError A e N hN L (Icc 1 ⌊N ^ (49 / 100 : ℝ)⌋₊) (actualRhoTwoStageCoefficient A e N hN L R) t

theorem canonicalGammaSmallPrefixError_eq_combined {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) (ht : A.primeForm (e (.inl 0)) L ≤ t) :
    canonicalGammaSmallPrefixError A e N hN L R t =
      actualCombinedBVSignedRootError A e N hN L R t -
        actualCombinedBVSignedRootError A e N hN L R (A.primeForm (e (.inl 0)) L) := by
  unfold canonicalGammaSmallPrefixError canonicalWeightedPrefixError canonicalRetainedPrefixError
    actualCombinedBVSignedRootError combinedBVPairCarrier
  simp only [sum_product, combinedBVRootWindow_eq_sub A e N hN _ _ _ _ ht, Complex.ofReal_sub,
    mul_sum, mul_sub, sum_sub_distrib]

def canonicalGammaSmallNormalizedError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) : ℂ :=
  finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (canonicalGammaSmallPrefixError A e N hN L R)

theorem canonicalGammaSmallNormalizedError_eq_combined {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    canonicalGammaSmallNormalizedError A e N hN L R = actualCombinedBVNormalizedError A e N hN L R := by
  have hform : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hLR) 1
  apply finiteAbelTransform_congr_on_Icc _ _ hform
  intro t ht
  exact canonicalGammaSmallPrefixError_eq_combined A e N hN L R t (mem_Icc.mp ht).1

theorem canonicalGammaSmallNormalizedError_pair_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (codeModulus N)] :
    ‖canonicalGammaSmallNormalizedError A e N hN L R‖ ≤ (1 / 1000000 : ℝ) * pairReference A N L R := by
  rw [canonicalGammaSmallNormalizedError_eq_combined A e N hN L R hLR]
  exact actualCombinedBVNormalizedError_pair_budget_M26 A e hD hN L R hNL hLR hRN hwindow

theorem fusedSieveCarrier_small_filter {N : ℝ} (hN : 1 ≤ N) :
    (fusedSieveCarrier N).filter (fun q ↦ q ≤ ⌊N ^ (49 / 100 : ℝ)⌋₊) = Icc 1 ⌊N ^ (49 / 100 : ℝ)⌋₊ := by
  have hcap : ⌊N ^ (49 / 100 : ℝ)⌋₊ ≤ ⌊N ^ (DispersionExponents.sieveLevel + 4 * sieveDelta ^ 2)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [DispersionExponents.sieveLevel, sieveDelta]))
  ext q
  simp only [fusedSieveCarrier, mem_filter, mem_Icc]
  omega

def canonicalRemainingPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) : ℂ :=
  canonicalWeightedPrefixError A e N hN L
    ((fusedSieveCarrier N).filter (fun q ↦ ⌊N ^ (49 / 100 : ℝ)⌋₊ < q)) (actualRhoTwoStageCoefficient A e N hN L R) t -
      (actualTwoStageMain A e N hN L R : ℂ) *
        canonicalWeightedPrefixError A e N hN L (rhoSieveCarrier N) (actualRhoCoefficient A N) t

theorem canonicalSignedPrimeError_split_combinedBV {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R t : ℕ) :
    canonicalSignedPrimeError A e N hN L R t = canonicalGammaSmallPrefixError A e N hN L R t +
      canonicalRemainingPrimeError A e N hN L R t := by
  unfold canonicalSignedPrimeError canonicalWeightedPrefixError
  rw [finite_threshold_split (fusedSieveCarrier N) ⌊N ^ (49 / 100 : ℝ)⌋₊,
    fusedSieveCarrier_small_filter (one_lt_of_M26_quarter_le hN).le]
  unfold canonicalGammaSmallPrefixError canonicalRemainingPrimeError canonicalWeightedPrefixError
  ring

/-- The original full signed normalized-Λ error has an already paid combined
BV piece, its explicit remaining root error and the original finite density comparison. -/
theorem retainedFullSignedRemainder_split_combinedBV {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) =
      canonicalGammaSmallNormalizedError A e N hN L R +
        finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
          (canonicalRemainingPrimeError A e N hN L R) +
            canonicalWindowLogMass A (e (.inl 0)) L R * canonicalSignedMain A e N hN L R := by
  rw [retainedFullSignedRemainder_eq_canonical_center A e N hN L R hLR]
  have heq : canonicalSignedPrimeError A e N hN L R =
      canonicalGammaSmallPrefixError A e N hN L R + canonicalRemainingPrimeError A e N hN L R :=
    funext (canonicalSignedPrimeError_split_combinedBV A e N hN L R)
  rw [heq, map_add]
  rfl

end

end Erdos287.PairPrimeMoment
