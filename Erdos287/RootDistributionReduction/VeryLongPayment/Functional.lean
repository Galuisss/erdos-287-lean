import Erdos287.RootDistributionReduction.VeryLongPayment.Budget
import Erdos287.RootDistributionReduction.VeryLongPayment.Split

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset SinglePrimeMoment BFMCoefficients

attribute [local irreducible] sieveDimension M26
  canonicalGammaVeryLongPrimeError canonicalGammaRemainingHBPrimeError

theorem retainedFullSignedRemainder_remaining_HB_error_M26 {n : ℕ}
    (A : IntegerTemplate sieveDimension) (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (σ : ℝ) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖retainedFullSignedRemainder A e N hN L R
        (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalGammaRemainingHBPrimeError A e N hN σ L R)‖ ≤
          (5 / 1000000 : ℝ) * pairReference A N L R := by
  have hΓ := retainedFullSignedRemainder_gamma_large_error_M26 A e hD hN L R hNL hLR hRN hwindow
  have hV := canonicalGammaVeryLongPrimeError_Abel_pair_budget_M26 A e hD hN σ L R hNL hLR hRN hwindow
  have he : canonicalGammaLargeUnitPrimeError A e N hN L R =
      canonicalGammaVeryLongPrimeError A e N hN σ L R +
        canonicalGammaRemainingHBPrimeError A e N hN σ L R :=
    funext (canonicalGammaLargeUnitPrimeError_split_veryLong A e N hN σ L R)
  rw [he, map_add] at hΓ
  have halg (a b c : ℂ) : a - c = (a - (b + c)) + b := by abel
  rw [halg _ (finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
    (canonicalGammaVeryLongPrimeError A e N hN σ L R))]
  exact (norm_add_le _ _).trans ((add_le_add hΓ hV).trans_eq (by ring))

end
end Erdos287.PairPrimeMoment
