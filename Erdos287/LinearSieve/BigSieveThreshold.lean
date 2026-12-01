import Erdos287.ThresholdBounds

/-! The fixed finite-depth Rosser error amplification is paid at `M26`. -/

namespace Erdos287.LinearSieve

noncomputable section

attribute [local irreducible] sieveDimension M26

private theorem power100_le_sieveDimension : 2 ^ 100 ≤ sieveDimension := by
  have hpow : (2 : ℕ) ^ 100 ≤ 2 ^ 16000000 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  have hm : (1 : ℕ) * 2 ^ 16000000 ≤ 26 * 2 ^ 16000000 :=
    Nat.mul_le_mul_right _ (by decide : 1 ≤ 26)
  unfold sieveDimension
  exact hpow.trans (by simpa only [one_mul] using hm)

theorem finiteRosser_error_budget_M26 {B : ℕ} (hB : B ≤ 10 ^ 18 + 10) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ((10 : ℝ) ^ 30) ^ B / Real.log (N ^ (1 / (10 : ℝ) ^ 18) / 2) ≤
      1 / (10 : ℝ) ^ 6 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hk8 : sieveDimension ≤ sieveDimension ^ 8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right sieveDimension_pos (by decide : 1 ≤ 8)
  have he : (100 * B + 100) + 3 ≤ 1024 * sieveDimension ^ 8 := by
    have hsmall : (100 * B + 100) + 3 ≤ (2 : ℕ) ^ 100 := by
      calc
        _ ≤ 100 * (10 ^ 18 + 10) + 103 := by omega
        _ ≤ _ := by norm_num
    have hdim := hsmall.trans power100_le_sieveDimension
    omega
  have hv := two_pow_le_log_of_M26_quarter_le (e := 100 * B + 100) he hN
  let A : ℝ := 2 ^ (100 * B)
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA1
  rw [pow_add] at hv
  change A * (2 : ℝ) ^ 100 ≤ Real.log N at hv
  have hC : ((10 : ℝ) ^ 30) ^ B ≤ A := by
    calc
      _ ≤ ((2 : ℝ) ^ 100) ^ B := pow_le_pow_left₀ (by positivity) (by norm_num) B
      _ = _ := (pow_mul _ _ _).symm
  have hlog : Real.log (N ^ (1 / (10 : ℝ) ^ 18) / 2) =
      (1 / (10 : ℝ) ^ 18) * Real.log N - Real.log 2 := by
    rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' (by norm_num), Real.log_rpow hN0]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoef : (1000001 : ℝ) ≤ (1 / (10 : ℝ) ^ 18) * (2 : ℝ) ^ 100 := by norm_num
  have hcoefA := mul_le_mul_of_nonneg_right hcoef hA0
  have hscaled := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 18)
  have hden : 1000000 * A ≤ Real.log (N ^ (1 / (10 : ℝ) ^ 18) / 2) := by
    rw [hlog]
    nlinarith
  have hden0 : 0 < Real.log (N ^ (1 / (10 : ℝ) ^ 18) / 2) :=
    lt_of_lt_of_le (by positivity : 0 < 1000000 * A) hden
  apply (div_le_iff₀ hden0).mpr
  calc
    _ ≤ A := hC
    _ ≤ Real.log (N ^ (1 / (10 : ℝ) ^ 18) / 2) / 1000000 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mpr (by simpa only [mul_comm] using hden)
    _ = _ := by norm_num; ring

theorem fixedRosser_error_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    ((10 : ℝ) ^ 30) ^ (10 ^ 18 + 10) / Real.log (N ^ (1 / (10 : ℝ) ^ 18) / 2) ≤
      1 / (10 : ℝ) ^ 6 := finiteRosser_error_budget_M26 le_rfl hN

end

end Erdos287.LinearSieve
