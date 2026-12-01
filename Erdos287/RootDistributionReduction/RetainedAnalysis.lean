import Erdos287.RootDistributionReduction.RetainedFullRange
import Erdos287.RootDistributionReduction.MangoldtRanges

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

theorem distributionTest_eq_retainedFull {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (g : ℕ → ℝ) :
    (distributionTest A e N hN L R g : ℂ) = retainedFullSignedRemainder A e N hN L R g := by
  unfold distributionTest
  exact (signed_range_eq_retainedFusedSignedRange A e N hN L R (actualCarrier A e N hN L R)
    (fun q hq ↦ actualCarrier_pos A e N hN L R hq) g).trans (retainedFusedSignedRange_full A e N hN L R g)

theorem distributionRemainder_eq_retainedFull {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (distributionRemainder A e N hN L R : ℂ) =
      retainedFullSignedRemainder A e N hN L R (A.primeIndicator (e (.inl 0))) := by
  rw [← distributionTest_prime A e N hN L R]
  exact distributionTest_eq_retainedFull A e N hN L R _

theorem mangoldtDistributionRemainder_eq_retainedFull {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) :
    (mangoldtDistributionRemainder A e N hN L R : ℂ) =
      retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) := by
  unfold mangoldtDistributionRemainder
  exact distributionTest_eq_retainedFull A e N hN L R _

/-- The BV, transition and super-square-root carriers keep the exact original
signed discrepancy under the retained-tuple representation. -/
theorem prime_root_range_eq_retainedFused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) :
    ((∑ q ∈ Q, actualCoefficient A e N hN L R q *
      rootClassRemainder A e N (one_lt_of_M26_quarter_le hN) L R q : ℝ) : ℂ) =
      retainedFusedSignedRange A e N hN L R Q (A.primeIndicator (e (.inl 0))) := by
  unfold rootClassRemainder
  simp only [← rootTestMass_prime A e N hN L R, ← singleTestMass_prime A e N hN L R]
  exact signed_range_eq_retainedFusedSignedRange A e N hN L R Q hQ _

theorem mangoldtRangeRemainder_eq_retainedFused {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) :
    (mangoldtRangeRemainder A e N hN L R Q : ℂ) =
      retainedFusedSignedRange A e N hN L R Q (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) := by
  unfold mangoldtRangeRemainder
  exact signed_range_eq_retainedFusedSignedRange A e N hN L R Q hQ _

theorem prime_distribution_budget_of_retained_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L)
    (hretained : ‖retainedFullSignedRemainder A e N hN L R
      (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r))‖ ≤ (9 / 1000000 : ℝ) * pairReference A N L R) :
    |distributionRemainder A e N hN L R| ≤ momentRelativeError * pairReference A N L R := by
  apply prime_distribution_budget_of_mangoldt_M26 A e hD hN L R hNL hRN hwindow
  rw [← Real.norm_eq_abs, ← Complex.norm_real, mangoldtDistributionRemainder_eq_retainedFull]
  exact hretained

end

end Erdos287.PairPrimeMoment
