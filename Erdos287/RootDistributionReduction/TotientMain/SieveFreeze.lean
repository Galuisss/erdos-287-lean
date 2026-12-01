import Erdos287.RootDistributionReduction.TotientMain.StageBounds
import Erdos287.RootDistributionReduction.TotientMain.CanonicalBridge

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment ZeroMomentMellin KernelIntegrals

theorem freeze_loss_dominates_linear (k W : ℕ) (hk : 1 ≤ k) (hW : 1 ≤ W) {v : ℝ} (hv : 1 ≤ v) :
    6 * (k : ℝ) * v ≤ (1000000000 : ℝ) * W * (k : ℝ) ^ (4 * k + 1) *
      (2 : ℝ) ^ (k ^ 5) * (1 + v) ^ (13 * k + 40) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hWR : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (4 * k + 1) := le_self_pow₀ hkR (by omega)
  have hvpow : v ≤ (1 + v) ^ (13 * k + 40) :=
    (by linarith : v ≤ 1 + v).trans (le_self_pow₀ (by linarith : 1 ≤ 1 + v) (by omega))
  calc
    _ = (6 : ℝ) * 1 * k * 1 * v := by ring
    _ ≤ _ := by
      gcongr <;> norm_num
      exact one_le_pow₀ (by norm_num)

attribute [local irreducible] sieveDimension M26

theorem sieve_freeze_linear_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    6 * (sieveDimension : ℝ) * Real.log N ≤ (rhoPrimeCutoff N : ℝ) - 1 :=
  (freeze_loss_dominates_linear sieveDimension _ sieveDimension_pos (preSieveModulus_pos _ _)
    (one_le_log_of_M26_quarter_le hN)).trans (freeze_loss_budget_M26 A hD hN)

/-- Uniform freezing of the actual stage primes in the complete finite BFM main. -/
theorem sieve_normalizedMain_large_prime_error_M26 {n W : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    (hW : 0 < W) (N : ℝ) (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ)
    {q : ℕ} (hq : actualTwoStageComplexCoefficient A e N hN L R q ≠ 0) :
    ‖normalizedMain W (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN)) -
      normalizedMain (W * q) (sieveMarkedCoefficients e N (one_lt_of_M26_quarter_le hN))‖ ≤
      (12 * (sieveDimension : ℝ) * Real.log N / ((rhoPrimeCutoff N : ℝ) - 1)) *
        (1 + Real.log N) ^ (12 * sieveDimension) * (2 : ℝ) ^ (sieveDimension ^ 5) := by
  have hN1 := one_lt_of_M26_quarter_le hN
  have hv := one_le_log_of_M26_quarter_le hN
  have hn := retained_dimension_le e
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun hz ↦ hq (hz ▸ ArithmeticFunction.map_zero))
  have hqreal : actualCoefficient A e N hN L R q ≠ 0 := by
    rw [actualTwoStageComplexCoefficient_apply] at hq
    exact Complex.ofReal_ne_zero.mp hq
  have hqN : (q : ℝ) ≤ N := (actualCoefficient_support_scale A e N hN L R hqreal).trans
    ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [DispersionExponents.sieveLevel] :
      DispersionExponents.sieveLevel ≤ 1)).trans_eq (Real.rpow_one _))
  have hlogq : Real.log q ≤ Real.log N := Real.log_le_log (by exact_mod_cast hq0) hqN
  have hlogq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hy : (1 : ℝ) < rhoPrimeCutoff N := by
    have hh := (rhoPrimeCutoff_bounds_M26 hN).1
    exact_mod_cast (show 1 < rhoPrimeCutoff N by omega)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlin := sieve_freeze_linear_budget_M26 A hD hN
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
  have he := normalizedMain_large_prime_exclusion_error (δ := sieveDelta) hW e sieveKernelH_pos hN1 hv hq0.ne' hy hlarge hsmall
  have hfactor : 6 * (n : ℝ) * Real.log q / (((rhoPrimeCutoff N : ℝ) - 1) * Real.log 2) ≤
      12 * (sieveDimension : ℝ) * Real.log N / ((rhoPrimeCutoff N : ℝ) - 1) := by
    apply (div_le_div_iff₀ (by positivity : 0 < ((rhoPrimeCutoff N : ℝ) - 1) * Real.log 2) (by linarith)).mpr
    have hh := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 12 * (sieveDimension : ℝ) * Real.log N by positivity)
    have hhd := mul_le_mul_of_nonneg_right hh (show 0 ≤ (rhoPrimeCutoff N : ℝ) - 1 by linarith)
    have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ 2 * ((rhoPrimeCutoff N : ℝ) - 1) by linarith)
    nlinarith only [hhd, hmul]
  have hkpow : (1 + Real.log N) ^ (12 * n) ≤ (1 + Real.log N) ^ (12 * sieveDimension) :=
    pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 12 hn)
  have hL1 : (∫ z, ‖kernelDensityPair sieveDimension sieveKernelH sieveDelta z‖) ≤
      (2 : ℝ) ^ (sieveDimension ^ 5) := by
    simpa only [weightedPairNorm_zero] using sieve_weightedPairNorm_l1_bound 0 (by unfold kernelDerivativeOrder; omega)
  exact he.trans (mul_le_mul (mul_le_mul hfactor hkpow (by positivity) (by positivity)) hL1
    (by positivity) (by positivity))

end

end Erdos287.PairPrimeMoment.TotientMain
