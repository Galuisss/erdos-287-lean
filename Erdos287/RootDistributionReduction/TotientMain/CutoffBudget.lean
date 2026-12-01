import Erdos287.RootDistributionReduction.TotientMain.Stability
import Erdos287.RootDistributionReduction.TinyReferenceBudget

namespace Erdos287.PairPrimeMoment.TotientMain

noncomputable section

open BFMCoefficients SinglePrimeMoment ZeroMomentMellin KernelIntegrals

theorem four_mul_small_root_le_cubic_root {v : ℝ} (hv : (10 : ℝ) ^ 60 ≤ v) :
    4 * v ^ (1 / 1000 : ℝ) ≤ v ^ (1 / 3 : ℝ) := by
  have hv0 : 0 < v := (by norm_num : (0 : ℝ) < 10 ^ 60).trans_le hv
  have hv1 : 1 ≤ v := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  let T := v ^ (1 / 6 : ℝ)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT6 : T ^ 6 = v := by dsimp [T]; rw [← Real.rpow_mul_natCast hv0.le]; norm_num
  have hT4 : 4 ≤ T := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 4) hT0 (by decide : 6 ≠ 0)).mp
    rw [hT6]
    exact (by norm_num : (4 : ℝ) ^ 6 ≤ 10 ^ 60).trans hv
  have hsmall : v ^ (1 / 1000 : ℝ) ≤ T := Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hT2 : T ^ 2 = v ^ (1 / 3 : ℝ) := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hv0.le]
    norm_num
  rw [← hT2]
  nlinarith only [mul_nonneg hT0 (sub_nonneg.mpr hT4), hsmall]

private theorem log_freezeLoss_bound (k D W : ℕ) (hk : 26 ≤ k) (hD : 0 < D) (hW : 0 < W)
    {v : ℝ} (hv : 1 ≤ v) :
    Real.log ((1000000000 : ℝ) * W * (k : ℝ) ^ (4 * k + 1) * (2 : ℝ) ^ (k ^ 5) *
      (1 + v) ^ (13 * k + 40)) ≤ (2 : ℝ) ^ (k ^ 8 + 4) *
        (Real.log ((10 : ℝ) ^ 100 * D * W * k) + Real.log (2 + v)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hlnk := Real.log_natCast_nonneg k
  have hlnD := Real.log_natCast_nonneg D
  have hlnW := Real.log_natCast_nonneg W
  have hln10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  let C := Real.log ((10 : ℝ) ^ 100 * D * W * k)
  have hC : C = 100 * Real.log 10 + Real.log D + Real.log W + Real.log k := by
    dsimp [C]
    rw [Real.log_mul (by positivity) hk0.ne', Real.log_mul (by positivity) hW0.ne',
      Real.log_mul (by positivity) hD0.ne', Real.log_pow]
    norm_num
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hC9 : 9 * Real.log 10 ≤ C := by rw [hC]; linarith
  have hCW : Real.log W ≤ C := by rw [hC]; linarith
  have hCk : Real.log k ≤ C := by rw [hC]; linarith
  have hC2 : Real.log 2 ≤ C := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    rw [hC]
    linarith
  have hk8 : k ≤ k ^ 8 := Nat.le_self_pow (by decide) k
  have hk58 : k ^ 5 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp := Nat.lt_two_pow_self (n := k ^ 8) |>.le
  have hp1 := Nat.one_le_two_pow (n := k ^ 8)
  have hcfix : k ^ 5 + 4 * k + 3 ≤ 2 ^ (k ^ 8 + 4) := by
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega
  have hcvar : 13 * k + 40 ≤ 2 ^ (k ^ 8 + 4) := by
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega
  have hfixed : 9 * Real.log 10 + Real.log W + (4 * (k : ℝ) + 1) * Real.log k +
      (k ^ 5 : ℕ) * Real.log 2 ≤ (2 : ℝ) ^ (k ^ 8 + 4) * C := by
    have hm := mul_le_mul_of_nonneg_left hCk (show 0 ≤ 4 * (k : ℝ) + 1 by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hC2 (show 0 ≤ ((k ^ 5 : ℕ) : ℝ) by positivity)
    have hcoef : ((k ^ 5 + 4 * k + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k ^ 8 + 4) := by exact_mod_cast hcfix
    have hb := mul_le_mul_of_nonneg_right hcoef hC0
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
    nlinarith only [hm, hm2, hC9, hCW, hb]
  have hvariable : ((13 * k + 40 : ℕ) : ℝ) * Real.log (1 + v) ≤
      (2 : ℝ) ^ (k ^ 8 + 4) * Real.log (2 + v) := by
    apply mul_le_mul _ (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by positivity)
    exact_mod_cast hcvar
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hW0.ne',
    Real.log_pow, Real.log_pow, Real.log_pow,
    show (1000000000 : ℝ) = 10 ^ 9 by norm_num, Real.log_pow]
  push_cast
  push_cast at hfixed
  dsimp only [C] at hfixed
  push_cast at hvariable
  nlinarith only [hfixed, hvariable]

attribute [local irreducible] sieveDimension M26

theorem preSieveModulus_le_rhoPrimeCutoff_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    preSieveModulus (preSieveCutoff sieveDimension) A.modulus ≤ rhoPrimeCutoff N := by
  let W := preSieveModulus (preSieveCutoff sieveDimension) A.modulus
  have hv := one_le_log_of_M26_quarter_le hN
  have hW0 : (0 : ℝ) < W := by exact_mod_cast preSieveModulus_pos _ _
  have hD0 : (0 : ℝ) < A.modulus := by exact_mod_cast A.modulus_pos
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hB : (W : ℝ) ≤ (10 : ℝ) ^ 100 * A.modulus * W * sieveDimension := by
    have hD1 : (1 : ℝ) ≤ A.modulus := by exact_mod_cast A.modulus_pos
    have hk1 : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
    nlinarith only [mul_le_mul_of_nonneg_left hD1 (show 0 ≤ (10 : ℝ) ^ 100 by positivity),
      mul_le_mul_of_nonneg_right hk1 (show 0 ≤ (10 : ℝ) ^ 100 * A.modulus * W by positivity)]
  have hlogB0 := Real.log_nonneg (show (1 : ℝ) ≤ (10 : ℝ) ^ 100 * A.modulus * W * sieveDimension by
    exact (by exact_mod_cast (preSieveModulus_pos _ _) : (1 : ℝ) ≤ W).trans hB)
  have hlogW := Real.log_le_log hW0 hB
  have hcoef : (1 : ℝ) ≤ 2 ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  have hlogvar : 0 ≤ Real.log (2 + Real.log N) := Real.log_nonneg (by linarith)
  have hscaled := mul_le_mul_of_nonneg_right hcoef (add_nonneg hlogB0 hlogvar)
  have hcommon := common_scale_bound hN (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD)
  have hlog : Real.log W ≤ (Real.log N) ^ (1 / 1000 : ℝ) := by
    calc
      _ ≤ Real.log ((10 : ℝ) ^ 100 * A.modulus * W * sieveDimension) := hlogW
      _ ≤ Real.log ((10 : ℝ) ^ 100 * A.modulus * W * sieveDimension) + Real.log (2 + Real.log N) := le_add_of_nonneg_right hlogvar
      _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) * (Real.log ((10 : ℝ) ^ 100 * A.modulus * W * sieveDimension) + Real.log (2 + Real.log N)) := by simpa only [one_mul] using hscaled
      _ ≤ _ := hcommon
  have hroot := four_mul_small_root_le_cubic_root (log_scale_lower_M26 hN)
  have hsmall : 1 ≤ (Real.log N) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hv (by norm_num)
  have hfloor := Selberg.log_floor_lower (Real.exp_pos ((Real.log N) ^ (1 / 3 : ℝ)))
    (by rw [Real.log_exp]; linarith : 2 ≤ Real.log (Real.exp ((Real.log N) ^ (1 / 3 : ℝ))))
  rw [Real.log_exp] at hfloor
  change (Real.log N) ^ (1 / 3 : ℝ) - 1 ≤ Real.log (rhoPrimeCutoff N : ℝ) at hfloor
  have hfinal : Real.log W ≤ Real.log (rhoPrimeCutoff N : ℝ) := by linarith
  have hy0 : (0 : ℝ) < rhoPrimeCutoff N := by
    have hh := (rhoPrimeCutoff_bounds_M26 hN).1
    exact_mod_cast (show 0 < rhoPrimeCutoff N by omega)
  exact_mod_cast (Real.exp_le_exp.mpr hfinal |>.trans_eq (Real.exp_log hy0)) |>.trans'
    (le_of_eq (Real.exp_log hW0).symm)

theorem freeze_loss_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (1000000000 : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
      (sieveDimension : ℝ) ^ (4 * sieveDimension + 1) * (2 : ℝ) ^ (sieveDimension ^ 5) *
      (1 + Real.log N) ^ (13 * sieveDimension + 40) ≤ (rhoPrimeCutoff N : ℝ) - 1 := by
  have hW0 : (0 : ℝ) < preSieveModulus (preSieveCutoff sieveDimension) A.modulus := by exact_mod_cast preSieveModulus_pos _ _
  have hk0 : (0 : ℝ) < sieveDimension := by exact_mod_cast sieveDimension_pos
  have hv := one_le_log_of_M26_quarter_le hN
  have hlog := log_freezeLoss_bound sieveDimension A.modulus
    (preSieveModulus (preSieveCutoff sieveDimension) A.modulus) sieveDimension_ge_26 A.modulus_pos
    (preSieveModulus_pos _ _) (one_le_log_of_M26_quarter_le hN)
  have hcommon := common_scale_bound hN (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD)
  have hsmall := four_mul_small_root_le_cubic_root (log_scale_lower_M26 hN)
  have hroot1 : 1 ≤ (Real.log N) ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (one_le_log_of_M26_quarter_le hN) (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hexp := Real.exp_le_exp.mpr (show (Real.log N) ^ (1 / 1000 : ℝ) + Real.log 2 ≤
      (Real.log N) ^ (1 / 3 : ℝ) by linarith)
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have hfloor := Nat.lt_floor_add_one (Real.exp ((Real.log N) ^ (1 / 3 : ℝ)))
  change Real.exp ((Real.log N) ^ (1 / 3 : ℝ)) < (rhoPrimeCutoff N : ℝ) + 1 at hfloor
  have hfour : (4 : ℝ) ≤ Real.exp ((Real.log N) ^ (1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp ((Real.log N) ^ (1 / 3 : ℝ))]
  have hden : Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) ≤ (rhoPrimeCutoff N : ℝ) - 1 := by linarith
  apply le_trans _ hden
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (1000000000 : ℝ) *
    preSieveModulus (preSieveCutoff sieveDimension) A.modulus * (sieveDimension : ℝ) ^ (4 * sieveDimension + 1) *
    (2 : ℝ) ^ (sieveDimension ^ 5) * (1 + Real.log N) ^ (13 * sieveDimension + 40))]
  exact Real.exp_le_exp.mpr (hlog.trans hcommon)

end

end Erdos287.PairPrimeMoment.TotientMain
