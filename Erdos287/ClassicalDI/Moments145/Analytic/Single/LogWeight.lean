import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.ZeroRounding
import Erdos287.SinglePrimeMoment.Finite
import Erdos287.SinglePrimeMoment.Support
import Erdos287.SinglePrimeMoment.LogWeight
import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.ClassicalDI.Moments145.Analytic.Single.Budget

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic
open KernelData.Coefficients MaynardSieve

attribute [local irreducible] sieveDimension M0

theorem log_fortyOne_modulus_small_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    Real.log (41 * (A.modulus : ℝ)) ≤ (1 / 100000000 : ℝ) * Real.log N := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by
    exact_mod_cast preSieveModulus_pos (preSieveCutoff sieveDimension) A.modulus
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hB : 41 * (A.modulus : ℝ) ≤ (10 : ℝ) ^ 100 * A.modulus *
      preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension := by
    have ht := mul_le_mul hW1 hk1 (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (A.modulus : ℝ))]
  have hlog := Real.log_le_log (by positivity : 0 < 41 * (A.modulus : ℝ)) hB
  have hlognonneg : 0 ≤ Real.log (41 * (A.modulus : ℝ)) := Real.log_nonneg (by linarith)
  have hcoef : (100000000 : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := by
    have hk : 27 ≤ sieveDimension ^ 8 + 4 := by
      have ht := Nat.pow_le_pow_right sieveDimension_pos (by decide : 1 ≤ 8)
      simp only [pow_one] at ht
      have := Threshold.dimension_ge_26
      omega
    exact (by norm_num : (100000000 : ℝ) ≤ 2 ^ 27).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hcommon := common_scale_arithmetic A.modulus_pos hD hN
  have hroot : (Real.log N) ^ (1 / 1000 : ℝ) ≤ Real.log N :=
    (Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hlogextra := Real.log_nonneg (show 1 ≤ 2 + Real.log N by linarith)
  have hm := mul_le_mul hcoef hlog hlognonneg (by positivity : 0 ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4))
  have htotal : 100000000 * Real.log (41 * (A.modulus : ℝ)) ≤ Real.log N := by
    apply hm.trans
    apply le_trans _ (hcommon.trans hroot)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlogextra) (by positivity)
  linarith only [htotal]

theorem sieve_primeForm_log_bounds_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L)
    (hRN : (R : ℝ) ≤ 40 * N) (i : Fin sieveDimension) (n : ℕ) (hn : n ∈ Finset.Ioc L R) :
    Real.log N ≤ Real.log (A.primeForm i n) ∧
      Real.log (A.primeForm i n) ≤ (1 + 1 / 100000000 : ℝ) * Real.log N := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_quarter_le hN).le
  have hpn : N ≤ (A.primeForm i n : ℝ) := hNL.trans
    ((by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le : (L : ℝ) ≤ n).trans
      (by exact_mod_cast (primeForm_gt_variable A i n).le))
  refine ⟨Real.log_le_log hN0 hpn, ?_⟩
  have ha : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hnN : (n : ℝ) ≤ 40 * N := (by exact_mod_cast (Finset.mem_Ioc.mp hn).2 : (n : ℝ) ≤ R).trans hRN
  have hpbound : (A.primeForm i n : ℝ) ≤ 41 * (A.modulus : ℝ) * N := by
    change ((A.primeSlopes i * n + 1 : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith [mul_le_mul ha hnN (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      mul_le_mul hD1 hN1 (by norm_num) (by positivity)]
  have hl := Real.log_le_log (hN0.trans_le hpn) hpbound
  rw [Real.log_mul (by positivity : 41 * (A.modulus : ℝ) ≠ 0) hN0.ne'] at hl
  have hsmall := log_fortyOne_modulus_small_M0 A hD hN
  linarith

theorem sieve_logPrimeMoment_sandwich_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L)
    (hRN : (R : ℝ) ≤ 40 * N) (i : Fin sieveDimension) :
    let lam := SieveModel.coefficients N (one_lt_of_quarter_le hN)
    let S := A.singlePrimeMoment (Finset.Ioc L R)
      (fun n ↦ if n ≡ 0 [MOD preSieveModulus (preSieveCutoff sieveDimension) A.modulus]
        then A.maynardWeight lam n else 0) i
    Real.log N * S ≤ logPrimeMoment A (preSieveCutoff sieveDimension) L R lam i ∧
      logPrimeMoment A (preSieveCutoff sieveDimension) L R lam i ≤
        (1 + 1 / 100000000 : ℝ) * Real.log N * S := by
  exact logPrimeMoment_sandwich A _ _ _ _ i _ _ (sieve_primeForm_log_bounds_M0 A hD hN L R hNL hRN i)

end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
