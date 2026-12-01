import Erdos287.ClassicalDI.Moments145.Analytic.ZeroFinite
import Erdos287.ClassicalDI.Moments145.Concrete

namespace Erdos287.ClassicalDI.Moments145.Analytic

noncomputable section

attribute [local irreducible] sieveDimension M0

theorem thousand_le_of_quarter_le {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) : 1000 ≤ N := by
  have hlog := Threshold.two_pow_le_log_of_quarter_le (e := 10)
    (by have hp := pow_pos sieveDimension_pos 10; omega) hN
  norm_num at hlog
  linarith [Real.log_le_sub_one_of_pos (Threshold.pos_of_quarter_le hN)]

theorem zeroMomentSum_eq_actual (A : IntegerTemplate sieveDimension) (N : ℝ) (hN : 1 < N) :
    zeroMomentSum A N hN (Template145.sieveWindowLower N) (Template145.sieveWindowUpper N) =
      ∑ r ∈ SieveModel.sieveSet A N, SieveModel.weight A N hN r := by
  classical
  rw [SieveModel.sieveSet, Template145.sum_finiteSieveWindow]
  unfold zeroMomentSum
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
  · simp [SieveModel.weight, SieveModel.modulus, SieveModel.preCutoff, h]
  · simp [SieveModel.weight, SieveModel.modulus, SieveModel.preCutoff, h]

theorem actual_zero_bounds (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    0 < zeroReference A N ∧
      (1 - momentError) * zeroReference A N ≤
        ∑ r ∈ SieveModel.sieveSet A N, SieveModel.weight A N (one_lt_of_quarter_le hN) r ∧
      (∑ r ∈ SieveModel.sieveSet A N, SieveModel.weight A N (one_lt_of_quarter_le hN) r) ≤
        (1 + momentError) * zeroReference A N := by
  have h := sieve_zeroMoment_bounds_M0 A hD hN _ _
    (Template145.sieveWindow_bounds (thousand_le_of_quarter_le hN)).2.2
  rw [zeroMomentSum_eq_actual] at h
  simpa only [zeroMomentReference, zeroReference, SieveModel.preCutoff, momentError,
    Moments145.smoothI, SieveModel.smoothI] using h


end

end Erdos287.ClassicalDI.Moments145.Analytic
