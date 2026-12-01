import Erdos287.RootDistributionReduction.TotientMain.DensityPayment

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open SinglePrimeMoment

attribute [local irreducible] sieveDimension M26

/-- In the original normalized-Λ functional, combined BV and the entire
signed Euler-density comparison leave only the explicit remaining ψ root sum. -/
theorem retainedFullSignedRemainder_remaining_error_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (FactorableUpper.codeModulus N)] :
    ‖retainedFullSignedRemainder A e N hN L R (fun r ↦ normalizedMangoldt (A.primeForm (e (.inl 0)) r)) -
      finiteAbelTransform (A.primeForm (e (.inl 0)) L) (A.primeForm (e (.inl 0)) R)
        (canonicalRemainingPrimeError A e N hN L R)‖ ≤ (2 / 1000000 : ℝ) * pairReference A N L R := by
  rw [retainedFullSignedRemainder_split_combinedBV A e N hN L R hLR]
  have heq (a b c : ℂ) : a + b + c - b = a + c := by ring
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add
    (canonicalGammaSmallNormalizedError_pair_budget_M26 A e hD hN L R hNL hLR hRN hwindow)
    (canonicalSignedMain_logMass_pair_budget_M26 A e hD hN L R hNL hLR)).trans_eq (by ring))

end

end Erdos287.PairPrimeMoment.TotientMain
