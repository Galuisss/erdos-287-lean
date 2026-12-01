import Erdos287.RootDistributionReduction.MangoldtBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26

def rootVonMangoldtPrefix {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q a t : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc (A.primeForm (e (.inl 0)) L) t,
    (ArithmeticFunction.vonMangoldt m : ℂ) * affineFiberWeight A (e (.inl 0)) L R
      (fun r ↦ (rootClassTestWeight A e N hN q a r : ℂ)) m

def rootAbelExpansion {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) : ℂ :=
  ∑ a ∈ rootClasses A (e (.inl 1)) q,
    (rootVonMangoldtPrefix A e N hN L R q a (A.primeForm (e (.inl 0)) R) /
        (Real.log (A.primeForm (e (.inl 0)) R) : ℂ) +
      ∑ t ∈ Finset.Ico (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R),
        rootVonMangoldtPrefix A e N hN L R q a t *
          ((Real.log t : ℂ)⁻¹ - (Real.log ((t + 1 : ℕ) : ℝ) : ℂ)⁻¹))

/-- Finite partial summation for the actual affine root classes, with the sieve
weight and the original window held fixed in every prefix. -/
theorem rootTestMass_mangoldt_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q : ℕ) (hLR : L ≤ R) :
    (rootTestMass A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q : ℂ) =
      rootAbelExpansion A e N hN L R q := by
  classical
  have hprimeLR : A.primeForm (e (.inl 0)) L ≤ A.primeForm (e (.inl 0)) R := by
    have ha := A.primeSlopes_pos (e (.inl 0))
    change A.primeSlopes (e (.inl 0)) * L + 1 ≤ A.primeSlopes (e (.inl 0)) * R + 1
    nlinarith
  unfold rootTestMass finiteRootMass rootAbelExpansion
  rw [complex_finset_sum]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = ((∑ r ∈ Finset.Ioc L R, rootClassTestWeight A e N hN q a r *
        normalizedMangoldt (A.primeForm (e (.inl 0)) r) : ℝ) : ℂ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      simp only [rootClassTestWeight, ite_mul, zero_mul]
    _ = ∑ m ∈ Finset.Ioc (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R),
        (ArithmeticFunction.vonMangoldt m : ℂ) * affineFiberWeight A (e (.inl 0)) L R
          (fun r ↦ (rootClassTestWeight A e N hN q a r : ℂ)) m / (Real.log m : ℂ) :=
      affine_normalizedMangoldt_sum A _ L R _
    _ = _ := finite_mangoldt_partial_summation _ _ _ hprimeLR

theorem rootVonMangoldtPrefix_eq_HB {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R q a t : ℕ) :
    rootVonMangoldtPrefix A e N hN L R q a t =
      ∑ b ∈ dyadicSlices (Finset.Ioc (A.primeForm (e (.inl 0)) L) t),
        let w := affineFiberWeight A (e (.inl 0)) L R
          (fun r ↦ (rootClassTestWeight A e N hN q a r : ℂ))
        let s := Finset.Ioc (A.primeForm (e (.inl 0)) L) t
        4 * dyadicFactorBlock s w b 1 - 6 * dyadicFactorBlock s w b 2 +
          4 * dyadicFactorBlock s w b 3 - dyadicFactorBlock s w b 4 := by
  exact mangoldt_dyadic_identity _ _

/-- Every finite carrier restriction has the same exact Abel expansion. -/
theorem mangoldtRange_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) (Q : Finset ℕ) :
    ((∑ q ∈ Q, actualCoefficient A e N hN L R q *
      (rootTestMass A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) q -
        LinearSieve.primeDensity q * singleTestMass A e N hN L R
          (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r))) : ℝ) : ℂ) =
      ∑ q ∈ Q, (actualCoefficient A e N hN L R q : ℂ) *
        (rootAbelExpansion A e N hN L R q - (LinearSieve.primeDensity q : ℂ) * rootAbelExpansion A e N hN L R 1) := by
  rw [← rootTestMass_one A e N hN L R, complex_finset_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    rootTestMass_mangoldt_Abel A e N hN L R q hLR,
    rootTestMass_mangoldt_Abel A e N hN L R 1 hLR]

theorem mangoldtDistributionRemainder_eq_Abel {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hLR : L ≤ R) :
    (mangoldtDistributionRemainder A e N hN L R : ℂ) =
      ∑ q ∈ actualCarrier A e N hN L R, (actualCoefficient A e N hN L R q : ℂ) *
        (rootAbelExpansion A e N hN L R q - (LinearSieve.primeDensity q : ℂ) * rootAbelExpansion A e N hN L R 1) := by
  unfold mangoldtDistributionRemainder distributionTest
  exact mangoldtRange_Abel A e N hN L R hLR (actualCarrier A e N hN L R)

end

end Erdos287.PairPrimeMoment
