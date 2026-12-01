import Erdos287.RootDistributionReduction.ModerateTypeI.Factorization
import Erdos287.RootDistributionReduction.VeryLongPayment.Functional

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26 actualUnitHBBox gammaLargeCoefficient

def moderateTypeIUnitHBOrder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (σ : ℝ) (j X t : ℕ) : ℂ := by
  classical
  exact ∑ block ∈ dyadicSlices (Ioc X t),
    ∑ box ∈ (activeFactorBoxes (Ioc X t) block j).filter
      (fun box ↦ hbBoxTypeI σ block j box ∧ ¬hbBoxVeryLong N σ block j box),
      actualUnitHBBox A e N hN f σ block j box X t

def nonTypeIUnitHBOrder {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (σ : ℝ) (j X t : ℕ) : ℂ := by
  classical
  exact ∑ block ∈ dyadicSlices (Ioc X t),
    ∑ box ∈ (activeFactorBoxes (Ioc X t) block j).filter
      (fun box ↦ ¬hbBoxTypeI σ block j box),
      actualUnitHBBox A e N hN f σ block j box X t

theorem remainingUnitHBOrder_split_moderate {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f : ArithmeticFunction ℂ)
    (σ : ℝ) (j X t : ℕ) :
    remainingUnitHBOrder A e N hN f σ j X t =
      moderateTypeIUnitHBOrder A e N hN f σ j X t + nonTypeIUnitHBOrder A e N hN f σ j X t := by
  classical
  unfold remainingUnitHBOrder moderateTypeIUnitHBOrder nonTypeIUnitHBOrder
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro block hblock
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro box hbox
  by_cases hI : hbBoxTypeI σ block j box <;>
    by_cases hV : hbBoxVeryLong N σ block j box <;> simp only [hI, hV, and_self,
      and_true, and_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      zero_add, add_zero]

def canonicalGammaModerateTypeIPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) : ℂ :=
  4 * moderateTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 1 (A.primeForm (e (.inl 0)) L) t -
  6 * moderateTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 2 (A.primeForm (e (.inl 0)) L) t +
  4 * moderateTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 3 (A.primeForm (e (.inl 0)) L) t -
  moderateTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 4 (A.primeForm (e (.inl 0)) L) t

def canonicalGammaNonTypeIPrimeError {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (N : ℝ)
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) : ℂ :=
  4 * nonTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 1 (A.primeForm (e (.inl 0)) L) t -
  6 * nonTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 2 (A.primeForm (e (.inl 0)) L) t +
  4 * nonTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 3 (A.primeForm (e (.inl 0)) L) t -
  nonTypeIUnitHBOrder A e N hN (gammaLargeCoefficient A e N hN L R) σ 4 (A.primeForm (e (.inl 0)) L) t

attribute [local irreducible] remainingUnitHBOrder moderateTypeIUnitHBOrder nonTypeIUnitHBOrder

theorem canonicalGammaRemainingHBPrimeError_split_moderate {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R t : ℕ) :
    canonicalGammaRemainingHBPrimeError A e N hN σ L R t =
      canonicalGammaModerateTypeIPrimeError A e N hN σ L R t +
        canonicalGammaNonTypeIPrimeError A e N hN σ L R t := by
  unfold canonicalGammaRemainingHBPrimeError canonicalGammaModerateTypeIPrimeError
    canonicalGammaNonTypeIPrimeError
  rw [remainingUnitHBOrder_split_moderate, remainingUnitHBOrder_split_moderate,
    remainingUnitHBOrder_split_moderate, remainingUnitHBOrder_split_moderate]
  ring

theorem retainedFullSignedRemainder_moderate_nonTypeI_error_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖retainedFullSignedRemainder A e N hN L R
        (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      (finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaModerateTypeIPrimeError A e N hN σ L R) +
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaNonTypeIPrimeError A e N hN σ L R))‖ ≤
          (5 / 1000000 : ℝ) * pairReference A N L R := by
  have h := retainedFullSignedRemainder_remaining_HB_error_M26 A e hD hN σ L R
    hNL hLR hRN hwindow
  have he : canonicalGammaRemainingHBPrimeError A e N hN σ L R =
      canonicalGammaModerateTypeIPrimeError A e N hN σ L R +
        canonicalGammaNonTypeIPrimeError A e N hN σ L R :=
    funext (canonicalGammaRemainingHBPrimeError_split_moderate A e N hN σ L R)
  rwa [he, map_add] at h

end

end Erdos287.PairPrimeMoment
