import Erdos287.ClassicalDI.NonSpectral.Density.StageBounds
import Erdos287.ClassicalDI.NonSpectral.Density.CanonicalBridge
import Erdos287.RootDistributionReduction.TotientMain.SieveFreeze

namespace Erdos287.ClassicalDI.NonSpectral.Density

noncomputable section

open MeasureTheory Erdos287.SinglePrimeMoment Erdos287.PairPrimeMoment
open Erdos287.PairPrimeMoment.TotientMain

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem sieve_freeze_linear_budget_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    6 * (sieveDimension : ℝ) * Real.log N ≤ (rhoPrimeCutoff N : ℝ) - 1 :=
  (freeze_loss_dominates_linear sieveDimension _ sieveDimension_pos (preSieveModulus_pos _ _)
    (Threshold.one_le_log_of_quarter_le hN)).trans (freeze_loss_budget_M0 A hD hN)

/-- Uniform freezing of the actual stage primes in the complete finite BFM main. -/
theorem sieve_normalizedMain_large_prime_error_M0 {n W : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hW : 0 < W) (N : ℝ) (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : SieveModel.complexCoefficient A e N hN L R q ≠ 0) :
    ‖normalizedMain W (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) -
      normalizedMain (W * q) (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)))‖ ≤
      (12 * (sieveDimension : ℝ) * Real.log N / ((rhoPrimeCutoff N : ℝ) - 1)) *
        (1 + Real.log N) ^ (12 * sieveDimension) * (2 : ℝ) ^ (sieveDimension ^ 5) := by
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hn := retained_dimension_le e
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun hz ↦ hq (hz ▸ ArithmeticFunction.map_zero))
  have hqreal : SieveModel.actualCoefficient A e N hN L R q ≠ 0 := by
    rw [SieveModel.complexCoefficient_apply] at hq
    exact Complex.ofReal_ne_zero.mp hq
  have hqN : (q : ℝ) ≤ N := (SieveModel.complexCoefficient_support_scale A e N hN L R hq).trans
    ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [bs] :
      bs ≤ 1)).trans_eq (Real.rpow_one _))
  have hlogq : Real.log q ≤ Real.log N := Real.log_le_log (by exact_mod_cast hq0) hqN
  have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hy : (1 : ℝ) < rhoPrimeCutoff N := by
    have hh := (rhoPrimeCutoff_bounds_M26 (Threshold.legacy_quarter_le hN)).1
    exact_mod_cast (show 1 < rhoPrimeCutoff N by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlin := sieve_freeze_linear_budget_M0 A hD hN
  have hnum : 3 * (n : ℝ) * Real.log q ≤ 3 * (sieveDimension : ℝ) * Real.log N := by
    gcongr
  have hsmall : 3 * n * Real.log q / (((rhoPrimeCutoff N : ℝ) - 1) * Real.log 2) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ((rhoPrimeCutoff N : ℝ) - 1) * Real.log 2)).mpr
    have hh := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (rhoPrimeCutoff N : ℝ) - 1 by linarith)
    nlinarith only [hnum, hlin, hh]
  have hlarge : ∀ p ∈ excludedPrimes W q, (rhoPrimeCutoff N : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have hpd := (mem_excludedPrimes hq0.ne' p).mp hp
    exact_mod_cast (actualTwoStage_prime_factors_large A e N hN L R hq p.property.1 hpd).le
  have he := normalizedMain_large_prime_exclusion_error (δ := δ) hW e KernelData.kernelH_pos hN1 hv hq0.ne' hy hlarge hsmall
  have hfactor : 6 * (n : ℝ) * Real.log q / (((rhoPrimeCutoff N : ℝ) - 1) * Real.log 2) ≤
      12 * (sieveDimension : ℝ) * Real.log N / ((rhoPrimeCutoff N : ℝ) - 1) := by
    apply (div_le_div_iff₀ (by positivity : 0 < ((rhoPrimeCutoff N : ℝ) - 1) * Real.log 2) (by linarith)).mpr
    have hh := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 12 * (sieveDimension : ℝ) * Real.log N by positivity)
    have hhd := mul_le_mul_of_nonneg_right hh (show 0 ≤ (rhoPrimeCutoff N : ℝ) - 1 by linarith)
    have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 2 * ((rhoPrimeCutoff N : ℝ) - 1) by linarith)
    nlinarith only [hhd, hmul]
  have hkpow : (1 + Real.log N) ^ (12 * n) ≤ (1 + Real.log N) ^ (12 * sieveDimension) :=
    pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 12 hn)
  have hL1 : (∫ z, ‖Moments145.Analytic.kernelDensityPair sieveDimension KernelData.kernelH δ z‖) ≤
      (2 : ℝ) ^ (sieveDimension ^ 5) := by
    simpa only [Moments145.Analytic.kernelDensityPair, Moments145.Analytic.weightedPairNorm, Moments145.Analytic.weightedKernelNorm,
      Moments145.Analytic.frequencyWeight, pow_zero, Finset.prod_const_one, mul_one, norm_mul] using Moments145.Analytic.sieve_weightedPairNorm_l1_bound 0 (by unfold KernelData.Integrals.kernelDerivativeOrder; omega)
  exact he.trans (mul_le_mul (mul_le_mul hfactor hkpow (by positivity) (by positivity)) hL1
    (by positivity) (by positivity))


end
end Erdos287.ClassicalDI.NonSpectral.Density
