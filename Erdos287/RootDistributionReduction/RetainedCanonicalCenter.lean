import Erdos287.RootDistributionReduction.RetainedCanonicalPoint
import Erdos287.RootDistributionReduction.CombinedBVWindow

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

def retainedCanonicalDensity {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (aux q : ℕ)
    (hcop : aux.Coprime (preSieveModulus U A.modulus)) : ℝ :=
  ∑ a ∈ retainedAuxiliaryRoots A e aux, retainedRootCoefficient A U e lam aux a hcop /
    ((A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * q)).totient : ℝ)

theorem retainedLabelMangoldtWindow_centered {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) (lam : (Fin n → ℕ) →₀ ℝ) (q aux L R : ℕ) [NeZero q]
    (haux : aux.Coprime (preSieveModulus U A.modulus)) (haux0 : 0 < aux)
    (hmain : q.Coprime (preSieveModulus U A.modulus * aux))
    (hslope : (A.primeSlopes (e (.inl 1))).Coprime q) :
    retainedLabelMangoldtWindow A U e lam q aux L R =
      canonicalRootClassPsiWindow A U e lam aux q haux hmain L R +
        ((R : ℝ) - L) * retainedCanonicalDensity A U e lam aux q haux := by
  rw [retainedLabelMangoldtWindow_canonical A U e lam q aux L R haux haux0 hmain hslope]
  unfold canonicalRootClassPsiWindow retainedCanonicalDensity
  exact finite_density_center _ _ _ _ _

attribute [local irreducible] sieveDimension M26

def actualCanonicalRootDensity {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q aux : ℕ) : ℝ := by
  classical
  exact if h : actualPoissonLabelGood A e N 1 aux q then
    retainedCanonicalDensity A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) aux q h.2.1 else 0

theorem actual_retainedLabelMangoldtWindow_centered {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q aux L R : ℕ) :
    retainedLabelMangoldtWindow A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q aux L R =
      combinedBVRootWindow A e N hN q aux L R + ((R : ℝ) - L) * actualCanonicalRootDensity A e N hN q aux := by
  classical
  by_cases h : actualPoissonLabelGood A e N 1 aux q
  · have hq : 0 < q := by simpa only [mul_one] using h.2.2.2.1
    letI : NeZero q := ⟨hq.ne'⟩
    have hmain : q.Coprime (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux) := by
      simpa only [mul_one] using h.2.2.2.2.1
    have hslope : (A.primeSlopes (e (.inl 1))).Coprime q := by simpa only [mul_one] using h.2.2.2.2.2
    rw [combinedBVRootWindow, dite_eq_left h, actualCanonicalRootDensity, dite_eq_left h]
    exact retainedLabelMangoldtWindow_centered A _ e _ q aux L R h.2.1 (Nat.pos_of_ne_zero h.1.ne_zero) hmain hslope
  · rw [actual_retainedLabelWindow_eq_zero_of_bad A e (one_lt_of_M26_quarter_le hN) q aux L R h,
      combinedBVRootWindow, dite_eq_right h, actualCanonicalRootDensity, dite_eq_right h, mul_zero, add_zero]

theorem actual_retainedLabelWindow_sum_centered {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (q L R : ℕ) :
    (∑ aux ∈ retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support,
      retainedLabelMangoldtWindow A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q aux L R) =
      ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN,
        (combinedBVRootWindow A e N hN q aux L R + ((R : ℝ) - L) * actualCanonicalRootDensity A e N hN q aux) := by
  classical
  calc
    _ = ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN,
        retainedLabelMangoldtWindow A (preSieveCutoff sieveDimension) e
          (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) q aux L R := by
      symm
      apply sum_subset (filter_subset _ _)
      intro aux haux hnot
      apply actual_retainedLabelWindow_eq_zero_of_bad A e (one_lt_of_M26_quarter_le hN) q aux L R
      intro hgood
      exact hnot (mem_filter.mpr ⟨haux, hgood.1, hgood.2.1⟩)
    _ = _ := sum_congr rfl (fun aux haux ↦ actual_retainedLabelMangoldtWindow_centered A e N hN q aux L R)

def canonicalRetainedPrefixError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q L R : ℕ) : ℂ :=
  ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN, (combinedBVRootWindow A e N hN q aux L R : ℂ)

def canonicalRetainedMain {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (q : ℕ) : ℂ :=
  ∑ aux ∈ combinedBVAuxiliaryLabels A e N hN, (actualCanonicalRootDensity A e N hN q aux : ℂ)

/-- The original retained λ-divisor prefix is exactly its canonical ψ root
error plus an explicit finite, signed totient-density main term. -/
theorem retainedDivisorPrimePrefix_eq_canonical_center {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L q t : ℕ) :
    retainedDivisorPrimePrefix A e N hN L q t =
      canonicalRetainedPrefixError A e N hN q (A.primeForm (e (.inl 0)) L) t +
        (((t : ℝ) - A.primeForm (e (.inl 0)) L : ℝ) : ℂ) * canonicalRetainedMain A e N hN q := by
  unfold retainedDivisorPrimePrefix
  rw [sum_product, retainedDivisorPrefix_eq_label_windows, actual_retainedLabelWindow_sum_centered A e N hN q]
  simp only [complex_finset_sum, Complex.ofReal_add, Complex.ofReal_mul, sum_add_distrib, ← mul_sum,
    canonicalRetainedPrefixError, canonicalRetainedMain]

end

end Erdos287.PairPrimeMoment
