import Erdos287.SieveWindow
import Erdos287.ZeroMomentMellin.FiniteMoment

/-! The actual finite sieve set, weight, and zero-prime moment on the tail window. -/

namespace Erdos287

noncomputable section

open ZeroMomentMellin

attribute [local irreducible] sieveDimension M26

def actualSieveSet (A : IntegerTemplate sieveDimension) (N : ℝ) : Finset ℕ :=
  finiteSieveWindow N (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)

def actualSieveWeight (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) : ℕ → ℝ :=
  A.maynardWeight (sieveCoefficients N hN)

def actualSieveZeroReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ :=
  zeroMomentReference A N (sieveWindowLower N) (sieveWindowUpper N)

theorem actualSieveWeight_nonneg (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) (n : ℕ) :
    0 ≤ actualSieveWeight A N hN n := A.maynardWeight_nonneg _ n

theorem actualSieveSet_subset (A : IntegerTemplate sieveDimension) {N : ℝ} (hN : 0 < N) :
    actualSieveSet A N ⊆
      Finset.Icc ⌈(6997 / 1000 : ℝ) * N⌉₊ ⌊(6999 / 1000 : ℝ) * N⌋₊ :=
  finiteSieveWindow_subset hN _

theorem sum_actualSieveWeight (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) :
    (∑ n ∈ actualSieveSet A N, actualSieveWeight A N hN n) =
      zeroMomentSum A N hN (sieveWindowLower N) (sieveWindowUpper N) :=
  sum_finiteSieveWindow N _ _

theorem actualSieveZeroReference_pos (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 0 < actualSieveZeroReference A N :=
  zeroMomentReference_pos A (one_lt_of_M26_quarter_le hN) _ _ (sieveWindow_bounds_M26 hN).2.2

theorem actualSieve_mass_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (1 - (1 / 100000 : ℝ)) * actualSieveZeroReference A N ≤
        ∑ n ∈ actualSieveSet A N, actualSieveWeight A N (one_lt_of_M26_quarter_le hN) n ∧
      (∑ n ∈ actualSieveSet A N, actualSieveWeight A N (one_lt_of_M26_quarter_le hN) n) ≤
        (1 + (1 / 100000 : ℝ)) * actualSieveZeroReference A N := by
  rw [sum_actualSieveWeight]
  exact (sieve_zeroMoment_bounds_M26 A hD hN _ _ (sieveWindow_bounds_M26 hN).2.2).2

theorem actualSieve_mass_pos (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    0 < ∑ n ∈ actualSieveSet A N, actualSieveWeight A N (one_lt_of_M26_quarter_le hN) n := by
  rw [sum_actualSieveWeight]
  exact sieve_zeroMomentSum_pos_M26 A hD hN _ _ (sieveWindow_bounds_M26 hN).2.2

end

end Erdos287
