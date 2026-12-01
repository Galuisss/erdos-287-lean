import Erdos287.EulerFactors.Threshold
import Erdos287.ClassicalDI.Threshold.All

namespace Erdos287.ClassicalDI.Moments145.Analytic

open EulerFactors

attribute [local irreducible] sieveDimension M0

theorem common_scale_arithmetic {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (2 : ℝ) ^ (sieveDimension ^ 8 + 4) *
      (Real.log ((10 : ℝ) ^ 100 * D *
        preSieveModulus (preSieveCutoff sieveDimension) D * sieveDimension) +
        Real.log (2 + Real.log N)) ≤ (Real.log N) ^ (1 / 1000 : ℝ) := by
  apply le_trans _ (Threshold.common_scale_preSieve hD hDbound hN)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Real.log_nonneg Threshold.one_le_spectralConstant
  linarith


theorem euler_error_budget_with_bad_primes {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {D : ℕ} (hD : 0 < D)
    (hDbound : D ≤ 2 ^ (sieveDimension ^ 10)) :
    (2 : ℝ) ^ (sieveDimension ^ 6) *
      ((preSieveCutoff sieveDimension : ℝ)⁻¹ +
        (1 + Real.log (preSieveCutoff sieveDimension : ℝ) + Real.log D) *
          (Real.log N) ^ (-(2 / 3 : ℝ)) +
        (Real.log N) ^ (-(1 / 3 : ℝ)) + (Real.log N)⁻¹) ≤
      (1 / 10000000000 : ℝ) / (sieveDimension : ℝ) ^ (4 * sieveDimension) :=
  euler_error_budget_of_fixed_log_loss sieveDimension Threshold.dimension_ge_26
    (bad_prime_log_budget Threshold.dimension_ge_26 hD hDbound)
    (Threshold.two_pow_le_log_of_quarter_le (by
      have hp : sieveDimension ^ 6 ≤ sieveDimension ^ 10 := Nat.pow_le_pow_right sieveDimension_pos (by decide)
      have hp1 : 1 ≤ sieveDimension ^ 10 := Nat.succ_le_of_lt (pow_pos sieveDimension_pos _)
      omega) hN)


end Erdos287.ClassicalDI.Moments145.Analytic
