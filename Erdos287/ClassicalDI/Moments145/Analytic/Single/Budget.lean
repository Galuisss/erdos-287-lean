import Erdos287.ClassicalDI.SieveModel.Core
import Erdos287.ClassicalDI.Moments145.Analytic.EulerPayment
import Erdos287.ClassicalDI.Moments145.ZeroRounding
import Erdos287.SinglePrimeMoment.Finite
import Erdos287.SinglePrimeMoment.Support
import Erdos287.SinglePrimeMoment.LogWeight
import Erdos287.ClassicalDI.KernelData.Core
import Erdos287.ClassicalDI.Moments145.Analytic.Single.Finite

namespace Erdos287.ClassicalDI.Moments145.Analytic.Single

noncomputable section

open Erdos287.SinglePrimeMoment
open Erdos287.ClassicalDI.Moments145.Analytic
open KernelData.Coefficients MaynardSieve ZeroMomentMellin

private theorem root_le_log_div {v : ℝ} (hv : (1000 : ℝ) ^ 2 ≤ v) :
    v ^ (1 / 1000 : ℝ) ≤ v / 1000 := by
  have hv1 : 1 ≤ v := by nlinarith
  have hroot : 1000 ≤ Real.sqrt v := by
    have ht := Real.sqrt_le_sqrt hv
    norm_num at ht
    exact ht
  calc
    _ ≤ Real.sqrt v := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
    _ ≤ _ := by nlinarith [Real.sq_sqrt (show 0 ≤ v by linarith),
      mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hroot)]

attribute [local irreducible] sieveDimension M0

/-- The fixed arithmetic scale, with its original symbolic dimension. -/
theorem fixed_scale_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
      sieveDimension ≤ N ^ (1 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hlog := common_scale_arithmetic A.modulus_pos hD hN
  have hB : 0 ≤ Real.log ((10 : ℝ) ^ 100 * A.modulus *
      preSieveModulus (preSieveCutoff sieveDimension) A.modulus * sieveDimension) := by
    apply Real.log_nonneg
    have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
    have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by
      exact_mod_cast preSieveModulus_pos (preSieveCutoff sieveDimension) A.modulus
    have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
    nlinarith [mul_le_mul hD1 hW1 (by norm_num) (by positivity), (by norm_num : (1 : ℝ) ≤ 10 ^ 100)]
  have hcoef : 1 ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  have hroot : (1000 : ℝ) ^ 2 ≤ Real.log N := by
    have ht := Threshold.two_pow_le_log_of_quarter_le (e := 20)
      (by have hp := pow_pos sieveDimension_pos 10; omega) hN
    exact (by norm_num : (1000 : ℝ) ^ 2 ≤ 2 ^ 20).trans ht
  apply Real.le_rpow_of_log_le hN0
  calc
    _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) *
        (Real.log ((10 : ℝ) ^ 100 * A.modulus * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
          sieveDimension) + Real.log (2 + Real.log N)) := by
      have ht := Real.log_nonneg (show 1 ≤ 2 + Real.log N by linarith)
      nlinarith
    _ ≤ _ := hlog.trans (root_le_log_div hroot) |>.trans_eq (by ring)

theorem arithmetic_scales_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) ≤ N ^ (1 / 1000 : ℝ) ∧
    41 * (A.modulus : ℝ) ≤ N ^ (1 / 1000 : ℝ) ∧
    (40000000000000 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by
  have hb := fixed_scale_M0 A hD hN
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have hW1 : (1 : ℝ) ≤ preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by
    exact_mod_cast preSieveModulus_pos (preSieveCutoff sieveDimension) A.modulus
  have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hDW := mul_le_mul hD1 hW1 (by norm_num) (by positivity)
  have hDk := mul_le_mul hD1 hk1 (by norm_num) (by positivity)
  have hWk := mul_le_mul hW1 hk1 (by norm_num) (by positivity)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hDk (by positivity : 0 ≤ (preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ))]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hWk (by positivity : 0 ≤ (A.modulus : ℝ))]
  · nlinarith [mul_le_mul_of_nonneg_left hDW (by positivity : 0 ≤ (sieveDimension : ℝ))]

theorem sieve_primeModulus_le_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {d e : Fin sieveDimension → ℕ}
    (hd : d ∈ (SieveModel.coefficients N (one_lt_of_quarter_le hN)).support)
    (he : e ∈ (SieveModel.coefficients N (one_lt_of_quarter_le hN)).support)
    (i : Fin sieveDimension) (L : ℕ) (hNL : N ≤ L) :
    primeModulus A (preSieveCutoff sieveDimension) i d e ≤ A.primeForm i L := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_quarter_le hN).le
  obtain ⟨hdp, hdN⟩ := SieveModel.coefficients_support _ hd
  obtain ⟨hep, heN⟩ := SieveModel.coefficients_support _ he
  have hp := lcm_product_le_support_product d e hdp hep
  have hW := (arithmetic_scales_M0 A hD hN).1
  have hQ : (divisorModulus A (preSieveCutoff sieveDimension) d e : ℝ) ≤ L := by
    unfold divisorModulus
    simp only [Nat.cast_mul]
    calc
      _ ≤ N ^ (1 / 1000 : ℝ) * (N ^ δ * N ^ δ) :=
        mul_le_mul hW ((by exact_mod_cast hp : ((∏ j, Nat.lcm (d j) (e j) : ℕ) : ℝ) ≤
          ((∏ j, d j : ℕ) : ℝ) * ((∏ j, e j : ℕ) : ℝ)).trans
            (mul_le_mul hdN heN (by positivity) (by positivity))) (by positivity) (by positivity)
      _ ≤ N := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
        exact (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [δ])).trans_eq (Real.rpow_one N)
      _ ≤ _ := hNL
  have hQnat : divisorModulus A (preSieveCutoff sieveDimension) d e ≤ L := by exact_mod_cast hQ
  change A.primeSlopes i * divisorModulus A (preSieveCutoff sieveDimension) d e ≤ A.primeSlopes i * L + 1
  exact (Nat.mul_le_mul_left _ hQnat).trans (Nat.le_succ _)

/-- A convenient majorant for the individual prime progression error. -/
theorem primeProgressionError_le {T : ℝ} (hT : 1 ≤ T) :
    primeProgressionError T ≤ 10000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := by
  have hl := Real.log_nonneg hT
  have hs : Real.sqrt T ≤ T ^ (31 / 32 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hlog : Real.log T ≤ (1 + Real.log T) ^ 2 := by nlinarith [sq_nonneg (Real.log T)]
  have hm := mul_le_mul hs hlog hl (by positivity : 0 ≤ T ^ (31 / 32 : ℝ))
  unfold primeProgressionError
  nlinarith [show 0 ≤ T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 by positivity]

theorem primeProgressionError_endpoint_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N T : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N ^ (1001 / 1000 : ℝ)) :
    primeProgressionError T ≤ N ^ (972 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_quarter_le hN).le
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hconst := (arithmetic_scales_M0 A hD hN).2.2
  have hlogT : Real.log T ≤ 2 * Real.log N := by
    have ht := Real.log_le_log (by linarith : 0 < T) hTN
    rw [Real.log_rpow hN0] at ht
    nlinarith
  have hlogs : (1 + Real.log T) ^ 2 ≤ 4 * (1 + Real.log N) ^ 2 := by
    have ht := Real.log_nonneg hT
    nlinarith [sq_nonneg (2 * (1 + Real.log N) - (1 + Real.log T)),
      mul_nonneg (show 0 ≤ 2 * (1 + Real.log N) - (1 + Real.log T) by linarith)
        (show 0 ≤ 2 * (1 + Real.log N) + (1 + Real.log T) by linarith)]
  have hpow : T ^ (31 / 32 : ℝ) ≤ N ^ (970 / 1000 : ℝ) := by
    calc
      _ ≤ (N ^ (1001 / 1000 : ℝ)) ^ (31 / 32 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hTN (by norm_num)
      _ = N ^ ((1001 / 1000 : ℝ) * (31 / 32)) := (Real.rpow_mul hN0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hlogbudget : (1 + Real.log N) ^ 2 ≤ N ^ (1 / 1000 : ℝ) := by
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + Real.log N)
      (by have := Threshold.dimension_ge_26; omega : 2 ≤ 2 * (sieveDimension - 1))).trans
        (zeroMoment_logarithmic_loss hN)
  calc
    _ ≤ 10000000000000 * T ^ (31 / 32 : ℝ) * (1 + Real.log T) ^ 2 := primeProgressionError_le hT
    _ ≤ 40000000000000 * N ^ (970 / 1000 : ℝ) * (1 + Real.log N) ^ 2 := by
      nlinarith [mul_le_mul hpow hlogs (sq_nonneg _) (by positivity : 0 ≤ N ^ (970 / 1000 : ℝ))]
    _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (970 / 1000 : ℝ) * N ^ (1 / 1000 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hconst (by positivity)) hlogbudget (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num

theorem primeForm_endpoint_le_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (i : Fin sieveDimension) (R : ℕ) (hR : (R : ℝ) ≤ 40 * N) :
    (A.primeForm i R : ℝ) ≤ N ^ (1001 / 1000 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_quarter_le hN).le
  have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
  have ha : (A.primeSlopes i : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus i)
  have hd := (arithmetic_scales_M0 A hD hN).2.1
  change ((A.primeSlopes i * R + 1 : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ 41 * (A.modulus : ℝ) * N := by
      nlinarith [mul_le_mul ha hR (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_le_mul hD1 hN1 (by norm_num) (by positivity)]
    _ ≤ N ^ (1 / 1000 : ℝ) * N := mul_le_mul_of_nonneg_right hd hN0.le
    _ = _ := by
      conv_lhs => rhs; rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN0]
      norm_num

theorem sieve_coefficient_mass_sq_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ d ∈ (SieveModel.coefficients N (one_lt_of_quarter_le hN)).support,
      |SieveModel.coefficients N (one_lt_of_quarter_le hN) d|) ^ 2 ≤ N ^ (1 / 500 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_quarter_le hN
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hfloor : (⌊N ^ δ⌋₊ : ℝ) ≤ N ^ δ := Nat.floor_le (by positivity)
  have hpowone : 1 ≤ N ^ δ := Real.one_le_rpow hN1.le (by norm_num [δ])
  have hfloorone : 1 ≤ ⌊N ^ δ⌋₊ := Nat.le_floor (by simpa using hpowone)
  have hfloorpos : (0 : ℝ) < ⌊N ^ δ⌋₊ := by exact_mod_cast hfloorone
  have hlog : Real.log ⌊N ^ δ⌋₊ ≤ Real.log N := by
    have ht := Real.log_le_log hfloorpos hfloor
    rw [Real.log_rpow hN0] at ht
    exact ht.trans (by norm_num [δ]; linarith)
  have hmass : 0 ≤ ∑ d ∈ (SieveModel.coefficients N hN1).support, |SieveModel.coefficients N hN1 d| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    _ ≤ ((⌊N ^ δ⌋₊ : ℝ) * (1 + Real.log ⌊N ^ δ⌋₊) ^ (sieveDimension - 1)) ^ 2 :=
      pow_le_pow_left₀ hmass (coefficients_l1_bound hN1) 2
    _ = (⌊N ^ δ⌋₊ : ℝ) ^ 2 * (1 + Real.log ⌊N ^ δ⌋₊) ^ (2 * (sieveDimension - 1)) := by
      rw [mul_pow, ← pow_mul]; congr 2; omega
    _ ≤ (N ^ δ) ^ 2 * (1 + Real.log N) ^ (2 * (sieveDimension - 1)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2)
        (pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊N ^ δ⌋₊ by
          exact_mod_cast hfloorone); linarith) (by linarith) _) (by positivity) (by positivity)
    _ ≤ (N ^ δ) ^ 2 * N ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (zeroMoment_logarithmic_loss hN) (by positivity)
    _ = N ^ (2 * δ + 1 / 1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [δ])

/-- The actual finite one-prime logarithmic moment, with every arithmetic error paid. -/
theorem sieve_logPrimeMoment_error_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R)
    (hRN : (R : ℝ) ≤ 40 * N) (i : Fin sieveDimension) :
    |logPrimeMoment A (preSieveCutoff sieveDimension) L R (SieveModel.coefficients N (one_lt_of_quarter_le hN)) i -
      ((R : ℝ) - L) * singlePrimeMain A (preSieveCutoff sieveDimension)
        (SieveModel.coefficients N (one_lt_of_quarter_le hN)) i| ≤ N ^ (98 / 100 : ℝ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_quarter_le hN
  have hL : Real.exp 128 ≤ (A.primeForm i L : ℝ) := by
    have hv : (128 : ℝ) ≤ Real.log N := by
      have ht := Threshold.two_pow_le_log_of_quarter_le (e := 7)
        (by have hp := pow_pos sieveDimension_pos 10; omega) hN
      norm_num at ht
      exact ht
    have hExp : Real.exp 128 ≤ N := (Real.le_log_iff_exp_le hN0).mp hv
    exact hExp.trans (hNL.trans (by exact_mod_cast (primeForm_gt_variable A i L).le))
  have hQ : ∀ d ∈ markedSupport (KernelData.Coefficients.coefficients sieveDimension KernelData.kernelH δ N KernelData.kernelH_pos hN1) i,
      ∀ e ∈ markedSupport (KernelData.Coefficients.coefficients sieveDimension KernelData.kernelH δ N KernelData.kernelH_pos hN1) i,
        primeModulus A (preSieveCutoff sieveDimension) i d e ≤ A.primeForm i L := by
    intro d hd e he
    exact sieve_primeModulus_le_M0 A hD hN (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1 i L hNL
  have herr := logPrimeMoment_error A KernelData.kernelH_pos hN1 (by norm_num [δ])
    (preSieveCutoff sieveDimension) L R i hNL hLR hL hQ
  change |logPrimeMoment A (preSieveCutoff sieveDimension) L R (SieveModel.coefficients N hN1) i -
    ((R : ℝ) - L) * singlePrimeMain A (preSieveCutoff sieveDimension) (SieveModel.coefficients N hN1) i| ≤ _ at herr
  have hLE : primeProgressionError (A.primeForm i L) ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M0 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i L by have := primeForm_gt_variable A i L; omega))
      (primeForm_endpoint_le_M0 A hD hN i L ((by exact_mod_cast hLR : (L : ℝ) ≤ R).trans hRN))
  have hRE : primeProgressionError (A.primeForm i R) ≤ N ^ (972 / 1000 : ℝ) :=
    primeProgressionError_endpoint_M0 A hD hN
      (by exact_mod_cast (show 1 ≤ A.primeForm i R by have := primeForm_gt_variable A i R; omega))
      (primeForm_endpoint_le_M0 A hD hN i R hRN)
  have htwo : (2 : ℝ) ≤ N ^ (1 / 1000 : ℝ) := by
    exact (by norm_num : (2 : ℝ) ≤ 40000000000000).trans (arithmetic_scales_M0 A hD hN).2.2
  have hE : primeProgressionError (A.primeForm i L) + primeProgressionError (A.primeForm i R) ≤
      N ^ (973 / 1000 : ℝ) := by
    calc
      _ ≤ 2 * N ^ (972 / 1000 : ℝ) := by linarith
      _ ≤ N ^ (1 / 1000 : ℝ) * N ^ (972 / 1000 : ℝ) := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  apply herr.trans
  calc
    _ ≤ N ^ (973 / 1000 : ℝ) * N ^ (1 / 500 : ℝ) :=
      mul_le_mul hE (sieve_coefficient_mass_sq_M0 hN) (sq_nonneg _) (by positivity)
    _ = N ^ (975 / 1000 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)

end

end Erdos287.ClassicalDI.Moments145.Analytic.Single
