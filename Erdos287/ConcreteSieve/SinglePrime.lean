import Erdos287.ConcreteSieve
import Erdos287.SinglePrimeMoment

/-! The actual first prime moment on the fixed tail window. -/

namespace Erdos287

noncomputable section

attribute [local irreducible] sieveDimension M26

def actualSievePrimeReference (A : IntegerTemplate sieveDimension) (N : ℝ) : ℝ :=
  SinglePrimeMoment.singlePrimeReference A N (sieveWindowLower N) (sieveWindowUpper N)

theorem actualSieve_singlePrime_eq (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N)
    (i : Fin sieveDimension) :
    A.singlePrimeMoment (actualSieveSet A N) (actualSieveWeight A N hN) i =
      SinglePrimeMoment.singlePrimeSum A N hN (sieveWindowLower N) (sieveWindowUpper N) i := by
  unfold SinglePrimeMoment.singlePrimeSum IntegerTemplate.singlePrimeMoment
  rw [actualSieveSet, finiteSieveWindow, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  unfold actualSieveWeight
  split_ifs <;> simp_all

theorem actualSieve_singlePrime_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) :
    0 < actualSievePrimeReference A N ∧
      (1 - (1 / 100000 : ℝ)) * actualSievePrimeReference A N ≤
        A.singlePrimeMoment (actualSieveSet A N)
          (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i ∧
      A.singlePrimeMoment (actualSieveSet A N)
          (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i ≤
        (1 + (1 / 100000 : ℝ)) * actualSievePrimeReference A N := by
  rw [actualSieve_singlePrime_eq]
  obtain ⟨hL, hR, hlength⟩ := sieveWindow_bounds_M26 hN
  exact SinglePrimeMoment.sieve_singlePrime_bounds_M26 A hD hN _ _ hL hR hlength i

theorem actualSieve_singlePrime_pos (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) :
    0 < A.singlePrimeMoment (actualSieveSet A N)
      (actualSieveWeight A N (one_lt_of_M26_quarter_le hN)) i := by
  obtain ⟨hpos, hl, hu⟩ := actualSieve_singlePrime_bounds A hD hN i
  exact (mul_pos (by norm_num) hpos).trans_le hl

end

end Erdos287
