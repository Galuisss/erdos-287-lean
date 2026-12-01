import Erdos287.RootDistributionReduction.CombinedBVWindow
import Erdos287.RootDistributionReduction.MangoldtBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients KernelIntegrals ZeroMomentMellin FactorableUpper

private theorem reference_log_coefficient (k : ℕ) : 4 * k + 1 ≤ 2 ^ (k ^ 8 + 4) := by
  have hp : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk8 : k ≤ k ^ 8 := Nat.le_self_pow (by decide) k
  calc
    4 * k + 1 ≤ 16 * 2 ^ k := by omega
    _ = 2 ^ (k + 4) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem reference_fixed_log_bound (k D W : ℕ) (hk : 26 ≤ k) (hD : 0 < D) (hW : 0 < W) :
    Real.log ((1000000000 : ℝ) * W * (k : ℝ) ^ (4 * k)) ≤
      (2 : ℝ) ^ (k ^ 8 + 4) * Real.log ((10 : ℝ) ^ 100 * D * W * k) := by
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
  have hC1 : 9 * Real.log 10 + Real.log W ≤ C := by rw [hC]; linarith
  have hCk : Real.log k ≤ C := by rw [hC]; linarith
  have hcoef : 4 * (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k ^ 8 + 4) := by exact_mod_cast reference_log_coefficient k
  calc
    _ = 9 * Real.log 10 + Real.log W + (4 * (k : ℝ)) * Real.log k := by
      rw [Real.log_mul (by positivity) (pow_ne_zero _ hk0.ne'), Real.log_mul (by norm_num) hW0.ne', Real.log_pow]
      rw [show (1000000000 : ℝ) = 10 ^ 9 by norm_num, Real.log_pow]
      push_cast
      ring
    _ ≤ (4 * (k : ℝ) + 1) * C := by
      have hm := mul_le_mul_of_nonneg_left hCk (by positivity : 0 ≤ 4 * (k : ℝ))
      nlinarith only [hm, hC1]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hC0

private theorem reference_loss_log_bound (k D W : ℕ) (hk : 26 ≤ k) (hD : 0 < D) (hW : 0 < W)
    {v : ℝ} (hv : 1 ≤ v) :
    Real.log ((1000000000 : ℝ) * W * (k : ℝ) ^ (4 * k) * v ^ k) ≤
      (2 : ℝ) ^ (k ^ 8 + 4) * (Real.log ((10 : ℝ) ^ 100 * D * W * k) + Real.log (2 + v)) := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hfixed := reference_fixed_log_bound k D W hk hD hW
  have hcoef : (k : ℝ) ≤ (2 : ℝ) ^ (k ^ 8 + 4) := by
    have h := (show (4 * k + 1 : ℕ) ≤ 2 ^ (k ^ 8 + 4) from reference_log_coefficient k)
    exact_mod_cast (show k ≤ 2 ^ (k ^ 8 + 4) by omega)
  have hlogv := Real.log_nonneg hv
  have hlog2 := Real.log_le_log hv0 (show v ≤ 2 + v by linarith)
  have hvariable := mul_le_mul hcoef hlog2 hlogv (by positivity : (0 : ℝ) ≤ 2 ^ (k ^ 8 + 4))
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hv0.ne'), Real.log_pow]
  push_cast
  nlinarith only [hfixed, hvariable]

private theorem small_root_le_tiny_log {v : ℝ} (hv : (10 : ℝ) ^ 60 ≤ v) :
    v ^ (1 / 1000 : ℝ) ≤ v / (10 : ℝ) ^ 18 := by
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 10 ^ 60).trans hv
  have hv1 : 1 ≤ v := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  have hsqrt : (10 : ℝ) ^ 18 ≤ Real.sqrt v := by
    apply (Real.le_sqrt (by positivity) hv0).mpr
    exact (by norm_num : ((10 : ℝ) ^ 18) ^ 2 ≤ 10 ^ 60).trans hv
  have hroot : v ^ (1 / 1000 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hh := mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hsqrt)
  have hs := Real.sq_sqrt hv0
  nlinarith only [hroot, hh, hs]

attribute [local irreducible] sieveDimension M26

theorem sieve_reference_fixed_loss_tiny_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (1000000000 : ℝ) * preSieveModulus (preSieveCutoff sieveDimension) A.modulus *
      (sieveDimension : ℝ) ^ (4 * sieveDimension) * (Real.log N) ^ sieveDimension ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hcommon := common_scale_bound hN (log_preSieve_budget sieveDimension_ge_26 A.modulus_pos hD)
  have hlog := reference_loss_log_bound sieveDimension A.modulus (preSieveModulus (preSieveCutoff sieveDimension) A.modulus)
    sieveDimension_ge_26 A.modulus_pos (preSieveModulus_pos _ _) (one_le_log_of_M26_quarter_le hN)
  apply Real.le_rpow_of_log_le hN0
  exact (hlog.trans hcommon).trans ((small_root_le_tiny_log (log_scale_lower_M26 hN)).trans_eq (by ring))

theorem tinyPowerSaving_error_le_pairReference_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hwindow : N / 1000 ≤ (R : ℝ) - L) {β : ℝ} (hβ : β + 1 / (10 : ℝ) ^ 18 ≤ 1) :
    N ^ β ≤ (1 / 1000000 : ℝ) * pairReference A N L R := by
  let norm := zeroMomentNormalizationR sieveDimension (preSieveCutoff sieveDimension) A.modulus N
  let K := (sieveDimension : ℝ) ^ (4 * sieveDimension)
  let X := (R : ℝ) - L
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le hN
  have hnorm : 0 < norm := zeroMomentNormalizationR_pos _ _ _ hN1
  have hK : 0 < K := pow_pos (by exact_mod_cast sieveDimension_pos) _
  have hmass : 1 ≤ K * sieveSmoothL := by simpa only [mul_comm] using (div_le_iff₀ hK).mp sieveSmoothL_lower_bound
  have hnorm_le := zeroMomentNormalizationR_le sieveDimension (preSieveCutoff sieveDimension) A.modulus hN1
  have hfixed := sieve_reference_fixed_loss_tiny_M26 A hD hN
  have hnormFixed : (1000000000 : ℝ) * norm * K ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    calc
      _ ≤ 1000000000 * ((preSieveModulus (preSieveCutoff sieveDimension) A.modulus : ℝ) * (Real.log N) ^ sieveDimension) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)) hK.le
      _ = _ := by dsimp [K]; ring
      _ ≤ _ := hfixed
  have hpow : N ^ β * N ^ (1 / (10 : ℝ) ^ 18) ≤ N := by
    rw [← Real.rpow_add hN0]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le hβ).trans_eq (Real.rpow_one N)
  have hpay : N ^ β * norm * K ≤ N / 1000000000 := by
    have hh := mul_le_mul_of_nonneg_left hnormFixed (Real.rpow_nonneg hN0.le β)
    nlinarith only [hh, hpow]
  have hpayX : N ^ β * norm * K ≤ (1 / 1000000 : ℝ) * X := by dsimp [X]; nlinarith only [hpay, hwindow]
  have hpaid : N ^ β * norm ≤ (1 / 1000000 : ℝ) * X * sieveSmoothL := by
    calc
      _ ≤ (N ^ β * norm) * (K * sieveSmoothL) := le_mul_of_one_le_right (by positivity) hmass
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hpayX sieveSmoothL_pos.le
        nlinarith only [hh]
  calc
    _ ≤ ((1 / 1000000 : ℝ) * X * sieveSmoothL) / norm := (le_div_iff₀ hnorm).mpr hpaid
    _ = _ := by unfold pairReference; dsimp [X, norm]; ring

theorem actualCombinedBVWindowError_pair_budget_M26 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (L R : ℕ) (hNL : N ≤ L) (hLR : L ≤ R) (hRN : (R : ℝ) ≤ 10 * N)
    (hwindow : N / 1000 ≤ (R : ℝ) - L) [NeZero (codeModulus N)] :
    ‖actualCombinedBVWindowError A e N hN L R‖ ≤ (1 / 1000000 : ℝ) * pairReference A N L R :=
  (actualCombinedBVWindowError_M26 A e hD hN L R hNL hLR hRN).trans
    (tinyPowerSaving_error_le_pairReference_M26 A hD hN L R hwindow (by norm_num [WeightedBV.bvMargin]))

end

end Erdos287.PairPrimeMoment
