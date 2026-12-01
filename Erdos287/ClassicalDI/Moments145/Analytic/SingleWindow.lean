import Erdos287.ClassicalDI.Moments145.Analytic.ZeroWindow
import Erdos287.ClassicalDI.Moments145.Analytic.SingleFinite

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

attribute [local irreducible] sieveDimension M0

theorem singlePrimeSum_eq_actual (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N)
    (i : Fin sieveDimension) :
    Single.singlePrimeSum A N hN (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N) i =
      A.singlePrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N hN) i := by
  classical
  unfold Single.singlePrimeSum IntegerTemplate.singlePrimeMoment
  rw [SieveModel.sieveSet, Template145.sum_finiteSieveWindow]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
  · simp [SieveModel.weight, SieveModel.modulus, SieveModel.preCutoff, h]
  · simp [SieveModel.weight, SieveModel.modulus, SieveModel.preCutoff, h]

theorem actual_single_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) :
    0 < primeReference A N ∧
      (1 - momentError) * primeReference A N ≤
        A.singlePrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_quarter_le hN)) i ∧
      A.singlePrimeMoment (SieveModel.sieveSet A N) (SieveModel.weight A N (one_lt_of_quarter_le hN)) i ≤
        (1 + momentError) * primeReference A N := by
  obtain ⟨hlo, hhi, hlen⟩ := Template145.sieveWindow_bounds (thousand_le_of_quarter_le hN)
  have h := Single.sieve_singlePrime_bounds_M0 A hD hN _ _ hlo hhi hlen i
  rw [singlePrimeSum_eq_actual] at h
  simpa only [Single.singlePrimeReference, primeReference, SieveModel.preCutoff, momentError,
    Moments145.smoothJ, SieveModel.smoothJ] using h


end

end Erdos287.ClassicalDI.Moments145.Analytic
