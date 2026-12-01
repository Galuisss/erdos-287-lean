import Erdos287.WeightedBV.Mean
import Erdos287.CommonScale

/-! The divisor-weighted prime mean at the common quarter threshold. -/

namespace Erdos287.WeightedBV

attribute [local irreducible] sieveDimension M26

/-- Half the dispersion margin used by the 26-group argument. -/
noncomputable def bvMargin : ℝ := 1 / 40000000000

private theorem sieveDimension_ge_1000 : 1000 ≤ sieveDimension := by
  unfold sieveDimension
  exact (show 1000 ≤ 26 * 2 ^ 6 by norm_num).trans (Nat.mul_le_mul_left 26
    (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide : 6 ≤ 16000000)))

private theorem weight_exponent_budget {h : ℕ} (hh : h ≤ 3000000000000000000) :
    5 + 2 ^ (2 * h) ≤ 2 ^ (sieveDimension ^ 8 + 4) := by
  have hk8 : 1000000000000000000000000 ≤ sieveDimension ^ 8 := by
    calc
      1000000000000000000000000 = 1000 ^ 8 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left sieveDimension_ge_1000 8
  have hP : 1 ≤ 2 ^ (2 * h) := one_le_pow₀ (by norm_num)
  calc
    5 + 2 ^ (2 * h) ≤ 2 ^ (2 * h) * 8 := by omega
    _ = 2 ^ (2 * h + 3) := by rw [pow_add]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by omega)

private theorem fixed_log_constant_budget :
    (10000000 : ℝ) ≤ (2 : ℝ) ^ (3 * sieveDimension ^ 6) := by
  have hk6 : 8 ≤ sieveDimension ^ 6 := by
    calc
      8 ≤ (2 : ℕ) ^ 6 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by have := sieveDimension_ge_26; omega) 6
  calc
    (10000000 : ℝ) ≤ 2 ^ 24 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem log_weight_prefactor_le {X : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    {h : ℕ} (hh : h ≤ 3000000000000000000) :
    Real.log (10000000 * (1 + Real.log X) ^ (5 + 2 ^ (2 * h))) ≤
      (Real.log X) ^ (1 / 1000 : ℝ) := by
  have hv := one_le_log_of_M26_quarter_le hX
  have hL : 0 < 1 + Real.log X := by linarith
  have hlogL : 0 ≤ Real.log (1 + Real.log X) := Real.log_nonneg (by linarith)
  have hK : ((5 + 2 ^ (2 * h) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := by
    exact_mod_cast weight_exponent_budget hh
  have hB : 1 ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  have hc : Real.log (10000000 : ℝ) ≤ 10000000 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000000)
    linarith
  have hlcompare : Real.log (1 + Real.log X) ≤ Real.log (2 + Real.log X) :=
    Real.log_le_log hL (by linarith)
  rw [Real.log_mul (by norm_num) (pow_pos hL _).ne', Real.log_pow]
  calc
    _ ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4) *
        (10000000 + Real.log (2 + Real.log X)) := by
      have hterm := mul_le_mul_of_nonneg_right hK hlogL
      have hc' := mul_le_mul_of_nonneg_right hB (by norm_num : (0 : ℝ) ≤ 10000000)
      have hl' := mul_le_mul_of_nonneg_left hlcompare
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (sieveDimension ^ 8 + 4))
      nlinarith
    _ ≤ _ := common_scale_bound hX fixed_log_constant_budget

theorem small_log_power_le_margin {X d : ℝ}
    (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X) (hd : bvMargin ≤ d) :
    (Real.log X) ^ (1 / 1000 : ℝ) ≤ d / 4 * Real.log X := by
  have hv := one_le_log_of_M26_quarter_le hX
  have h80 : (2 : ℝ) ^ 80 ≤ Real.log X :=
    two_pow_le_log_of_M26_quarter_le (by have := threshold_exponent_ge_1024; omega) hX
  have hsq : (160000000000 : ℝ) ^ 2 ≤ Real.log X := by
    exact (show (160000000000 : ℝ) ^ 2 ≤ 2 ^ 80 by norm_num).trans h80
  have hv0 : 0 ≤ Real.log X := by linarith
  have hroot : 160000000000 ≤ Real.sqrt (Real.log X) := by
    have hh := Real.sqrt_le_sqrt hsq
    norm_num at hh
    exact hh
  have hrootprod := mul_nonneg (Real.sqrt_nonneg (Real.log X)) (sub_nonneg.mpr hroot)
  have hdprod := mul_le_mul_of_nonneg_right hd hv0
  dsimp [bvMargin] at hdprod
  calc
    _ ≤ Real.sqrt (Real.log X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
    _ ≤ Real.log X / 160000000000 := by
      nlinarith [Real.sq_sqrt hv0]
    _ ≤ _ := by nlinarith

/-- An explicit logarithmic budget pays the weighted B1 prefactor. -/
theorem divisorWeightedMean_power_saving_of_log_budget (h : ℕ) {X d : ℝ}
    (hX : Real.exp 256 ≤ X) (hd : 0 < d) (hd' : d ≤ 1 / 1000)
    (hbudget : Real.log (10000000 * (1 + Real.log X) ^ (5 + 2 ^ (2 * h))) ≤
      d / 4 * Real.log X)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    divisorWeightedMean h X Q ≤ X ^ (1 - d / 4) := by
  have hX2 := Erdos287.BombieriVinogradov.exp_256_two_le hX
  have hXpos : 0 < X := by linarith
  have hlX := Real.log_nonneg (show 1 ≤ X by linarith)
  have hfactor : 10000000 * (1 + Real.log X) ^ (5 + 2 ^ (2 * h)) ≤ X ^ (d / 4) := by
    apply Real.le_rpow_of_log_le hXpos
    simpa only [mul_comm] using hbudget
  calc
    _ ≤ 10000000 * (1 + Real.log X) ^ (5 + 2 ^ (2 * h)) * X ^ (1 - d / 2) :=
      divisorWeightedMean_explicit h hX hd hd' Q hQ
    _ ≤ X ^ (d / 4) * X ^ (1 - d / 2) := by gcongr
    _ = X ^ (1 - d / 4) := by rw [← Real.rpow_add hXpos]; congr 1; ring

/-- Common-start weighted B1, uniform over all divisor orders needed by root multiplicities. -/
theorem divisorWeightedMean_M26 {h : ℕ} (hh : h ≤ 3000000000000000000)
    {X d : ℝ} (hX : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ X)
    (hd : bvMargin ≤ d) (hd' : d ≤ 1 / 1000)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ X ^ (1 / 2 - d)) :
    divisorWeightedMean h X Q ≤ X ^ (1 - d / 4) := by
  have hXpos := pos_of_M26_quarter_le hX
  have h256 : 256 ≤ Real.log X := by
    have hh := two_pow_le_log_of_M26_quarter_le (e := 8)
      (by have := threshold_exponent_ge_1024; omega) hX
    norm_num at hh
    exact hh
  have hXexp : Real.exp 256 ≤ X := by
    simpa only [Real.exp_log hXpos] using Real.exp_le_exp.mpr h256
  apply divisorWeightedMean_power_saving_of_log_budget h hXexp
    ((by norm_num [bvMargin] : 0 < bvMargin).trans_le hd) hd' _ Q hQ
  exact (log_weight_prefactor_le hX hh).trans (small_log_power_le_margin hX hd)

end Erdos287.WeightedBV
