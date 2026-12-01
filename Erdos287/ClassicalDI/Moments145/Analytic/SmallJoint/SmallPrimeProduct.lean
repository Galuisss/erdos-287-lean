import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.Analytic.FourierTails
import Erdos287.ClassicalDI.Moments145.Analytic.ModelValues
import Erdos287.ClassicalDI.KernelData.SmallPrimeBudget
import Erdos287.SinglePrimeMoment.SmallJointHighFrequency
import Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint.AugmentedFourier
import Erdos287.Mertens.Threshold
import Erdos287.Mertens.PreSievedProducts
import Erdos287.Selberg.Threshold

namespace Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic

open MeasureTheory KernelData.Coefficients ZeroMomentMellin Erdos287.KernelIntegrals KernelData.Integrals Real

attribute [local irreducible] sieveDimension M0

theorem rhoPrimeCutoff_bounds_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    2 ≤ rhoPrimeCutoff N ∧ 80 ≤ log (rhoPrimeCutoff N : ℝ) ∧
      log (rhoPrimeCutoff N : ℝ) ≤ (log N) ^ (1 / 3 : ℝ) := by
  let H := (log N) ^ (1 / 3 : ℝ)
  have hN0 := Threshold.pos_of_quarter_le hN
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hc : H ^ 3 = log N := by
    dsimp [H]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ log N)]
    norm_num
  have h100 : 100 ≤ H := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 100) hH0 (by decide : 3 ≠ 0)).mp
    rw [hc]
    have ht := Threshold.two_pow_le_log_of_quarter_le (e := 20) (by have hp := pow_pos sieveDimension_pos 10; omega) hN
    exact (by norm_num : (100 : ℝ) ^ 3 ≤ 2 ^ 20).trans ht
  have hfloor := Selberg.log_floor_lower (exp_pos H) (by rw [log_exp]; linarith : 2 ≤ log (exp H))
  rw [log_exp] at hfloor
  change H - 1 ≤ log (rhoPrimeCutoff N : ℝ) at hfloor
  have h80 : 80 ≤ log (rhoPrimeCutoff N : ℝ) := by linarith
  have hy2 : 2 ≤ rhoPrimeCutoff N := by
    have hl := log_le_self (Nat.cast_nonneg (rhoPrimeCutoff N))
    exact_mod_cast (show (2 : ℝ) ≤ rhoPrimeCutoff N by linarith)
  refine ⟨hy2, h80, ?_⟩
  have hf : (rhoPrimeCutoff N : ℝ) ≤ exp H := Nat.floor_le (exp_pos H).le
  have hl := log_le_log (show (0 : ℝ) < rhoPrimeCutoff N by exact_mod_cast (by omega : 0 < rhoPrimeCutoff N)) hf
  rw [log_exp] at hl
  exact hl

private theorem cutoff_le_floor_exp_root (k : ℕ) {v : ℝ}
    (hv : (2 : ℝ) ^ (2 * k ^ 6 * 3) ≤ v) : preSieveCutoff k ≤ ⌊exp (v ^ (1 / 3 : ℝ))⌋₊ := by
  have hv0 : 0 ≤ v := (by positivity : 0 ≤ (2 : ℝ) ^ (2 * k ^ 6 * 3)).trans hv
  let H := v ^ (1 / 3 : ℝ)
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hc : H ^ 3 = v := by
    dsimp [H]
    rw [← Real.rpow_mul_natCast hv0]
    norm_num
  have hu : (preSieveCutoff k : ℝ) ^ 3 ≤ v := by
    simpa only [preSieveCutoff, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using hv
  have hUH : (preSieveCutoff k : ℝ) ≤ H :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hH0 (by decide : 3 ≠ 0)).mp (by rw [hc]; exact hu)
  apply Nat.le_floor
  exact hUH.trans (by have ht := Real.add_one_le_exp H; linarith)

theorem cutoff_le_rhoPrimeCutoff_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    preSieveCutoff sieveDimension ≤ rhoPrimeCutoff N := by
  have hk0 := sieveDimension_pos
  have hk6 : 1 ≤ sieveDimension ^ 6 := Nat.succ_le_of_lt (pow_pos hk0 6)
  have hk610 : sieveDimension ^ 6 ≤ sieveDimension ^ 10 := Nat.pow_le_pow_right hk0 (by decide)
  exact cutoff_le_floor_exp_root sieveDimension
    (Threshold.two_pow_le_log_of_quarter_le (e := 2 * sieveDimension ^ 6 * 3) (by omega) hN)

theorem smallPrimeProduct_inv_bound_M0 (A : IntegerTemplate sieveDimension) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (Mertens.preSievedPrimeProduct (rhoPrimeCutoff N) (preSieveModulus (preSieveCutoff sieveDimension) A.modulus))⁻¹ ≤
      (2 + log N) ^ 4 := by
  obtain ⟨hy2, hy80, hyupper⟩ := rhoPrimeCutoff_bounds_M0 hN
  have hv := Threshold.one_le_log_of_quarter_le hN
  apply (preSievedPrimeProduct_inv_le (W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus) hy2 hy80).trans
  have hH : (log N) ^ (1 / 3 : ℝ) ≤ log N :=
    (Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hlinear : 6 * log N ≤ (2 + log N) ^ 2 := by nlinarith [sq_nonneg (log N - 1)]
  exact (mul_le_mul_of_nonneg_left (hyupper.trans hH) (by norm_num : (0 : ℝ) ≤ 6)).trans
    (hlinear.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 2 + log N) (by decide : 2 ≤ 4)))

end

end Erdos287.ClassicalDI.Moments145.Analytic.SmallJoint
