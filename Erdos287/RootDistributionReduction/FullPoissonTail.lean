import Erdos287.RootDistributionReduction.SmoothLabelSupport
import Erdos287.RootDistributionReduction.SmoothColumnExpansion

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset

theorem canonical_prime_modulus_pos {k n : ℕ} (A : IntegerTemplate k) (U : ℕ)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin k) {aux main : ℕ} (haux : 0 < aux) (hmain : 0 < main) :
    0 < A.primeSlopes (e (.inl 0)) * (preSieveModulus U A.modulus * aux * main) :=
  Nat.mul_pos (A.primeSlopes_pos _) (Nat.mul_pos (Nat.mul_pos (preSieveModulus_pos _ _) haux) hmain)

attribute [local irreducible] sieveDimension M26

/-- A complete finite main-frequency sum. The gate records precisely the
arithmetic conditions forced by the actual nonzero λ column. -/
def actualSmoothedRootPairTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) (M : ℝ) : ℂ := by
  classical
  exact if h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂ then
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    let q₁ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))
    let q₂ := A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))
    letI : NeZero q₁ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero q₂ := ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    let lam := sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)
    productRootPairTruncation (retainedAuxiliaryRoots A e aux₁) (retainedAuxiliaryRoots A e aux₂)
      (retainedRootWFWeight A _ e lam f aux₁ r₁ h.1.2.1)
      (retainedRootWFWeight A _ e lam f aux₂ r₂ h.2.2.1) N M q₁ q₂
      (fun a ↦ canonicalPrimeResidue A _ e aux₁ (r₁ * short) a h.1.2.1 h.1.2.2.2.2.1)
      (fun a ↦ canonicalPrimeResidue A _ e aux₂ (r₂ * short) a h.2.2.1 h.2.2.2.2.2.1) v₁ v₂
  else 0

theorem actual_smoothedRootPair_everywhere_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (short v₁ v₂ aux₁ r₁ aux₂ r₂ : ℕ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrN₁ : (r₁ : ℝ) ≤ N ^ (3 : ℕ)) (hrN₂ : (r₂ : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖smoothedRootColumnPair A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short v₁ v₂ aux₁ r₁ aux₂ r₂ M -
        actualSmoothedRootPairTruncation A e N hN f short v₁ v₂ aux₁ r₁ aux₂ r₂ M‖ ≤ N ^ (-89 : ℝ) := by
  classical
  by_cases h : actualPoissonLabelGood A e N short aux₁ r₁ ∧ actualPoissonLabelGood A e N short aux₂ r₂
  · unfold actualSmoothedRootPairTruncation
    rw [dite_eq_left h]
    letI : NeZero (r₁ * short) := ⟨h.1.2.2.2.1.ne'⟩
    letI : NeZero (r₂ * short) := ⟨h.2.2.2.2.1.ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₁ * (r₁ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.1.1.ne_zero) h.1.2.2.2.1).ne'⟩
    letI : NeZero (A.primeSlopes (e (.inl 0)) * (preSieveModulus (preSieveCutoff sieveDimension) A.modulus * aux₂ * (r₂ * short))) :=
      ⟨(canonical_prime_modulus_pos A _ e (Nat.pos_of_ne_zero h.2.1.ne_zero) h.2.2.2.2.1).ne'⟩
    exact actual_smoothedRootColumnPair_tail_M26 A _ e hN hM hMN f hf aux₁ aux₂ r₁ r₂ short v₁ v₂ hv₁ hv₂
      h.1.1 h.2.1 h.1.2.1 h.2.2.1 h.1.2.2.1 h.2.2.2.1 hr₁ hr₂ hrN₁ hrN₂
      h.1.2.2.2.2.1 h.2.2.2.2.2.1 h.1.2.2.2.2.2 h.2.2.2.2.2.2
  · have hc : smoothedRootColumnPair A (preSieveCutoff sieveDimension) e
        (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f short v₁ v₂ aux₁ r₁ aux₂ r₂ M = 0 := by
      by_contra hc
      exact h (actual_smoothedRootColumnPair_label_good A e (one_lt_of_M26_quarter_le hN) f
        short v₁ v₂ aux₁ r₁ aux₂ r₂ M hv₁ hv₂ hc)
    simp only [hc, actualSmoothedRootPairTruncation, dite_eq_right h, sub_zero, norm_zero]
    exact Real.rpow_nonneg (pos_of_M26_quarter_le hN).le _

def actualSmoothedCRTTruncation {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (T : Finset ℕ) (short v₁ v₂ : ℕ) (M : ℝ) : ℂ :=
  ∑ d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
    actualSmoothedRootPairTruncation A e N hN f short v₁ v₂
      (d (false, false)) (d (false, true)) (d (true, false)) (d (true, true)) M

theorem actual_smoothedCRT_all_labels_tail_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) {N M : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hM : 1 ≤ M) (hMN : M ≤ N) (f : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (T : Finset ℕ)
    (hT : ∀ r ∈ T, 0 < r ∧ (r : ℝ) ≤ N ^ (3 : ℕ)) (short v₁ v₂ : ℕ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ‖smoothedCRTColumnPair A (preSieveCutoff sieveDimension) e
      (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) f T short v₁ v₂ M -
      actualSmoothedCRTTruncation A e N hN f T short v₁ v₂ M‖ ≤
      ((pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T).card : ℝ) * N ^ (-89 : ℝ) := by
  classical
  rw [smoothedCRTColumnPair_eq_labels, actualSmoothedCRTTruncation, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ pairLabelCarrier (retainedLabelCarrier (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)).support) T,
        N ^ (-89 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hmem := (mem_pairLabelCarrier _ _ d).mp hd
      exact actual_smoothedRootPair_everywhere_tail_M26 A e hN hM hMN f hf short v₁ v₂ _ _ _ _ hv₁ hv₂
        (hT _ hmem.2.1).1 (hT _ hmem.2.2.2).1 (hT _ hmem.2.1).2 (hT _ hmem.2.2.2).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end

end Erdos287.PairPrimeMoment
