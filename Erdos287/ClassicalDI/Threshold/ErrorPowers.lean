import Erdos287.ClassicalDI.Threshold.CommonScale

/-! Fixed power-loss and stretched-exponential payments at every classical inner scale. -/

namespace Erdos287.ClassicalDI.Threshold

attribute [local irreducible] ClassicalDI.sieveDimension ClassicalDI.M0
  ClassicalDI.blockSize ClassicalDI.groupCount spectralConstant spectralConstantNat

theorem dyadic_rpow_lower {v a : ℝ} {m e : ℕ} (ha : 0 ≤ a)
    (hv : (2 : ℝ) ^ m ≤ v) (he : (e : ℝ) ≤ (m : ℝ) * a) :
    (2 : ℝ) ^ e ≤ v ^ a := by
  calc
    (2 : ℝ) ^ e = (2 : ℝ) ^ (e : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = ((2 : ℝ) ^ m) ^ a := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hv ha

theorem log_ge_two_pow_thousand {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) : (2 : ℝ) ^ 1000 ≤ Real.log x := by
  apply two_pow_le_log_of_quarter_le _ hx
  have hp : 1 ≤ ClassicalDI.sieveDimension ^ 10 :=
    Nat.succ_le_of_lt (pow_pos ClassicalDI.sieveDimension_pos _)
  omega

theorem small_power_le_tiny_linear {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    v ^ (1 / 1000 : ℝ) ≤ (1 / 10 ^ 12 : ℝ) * v := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < 2 ^ 1000).trans_le hv
  have hlarge : (10 : ℝ) ^ 12 ≤ v ^ (999 / 1000 : ℝ) :=
    (by norm_num : (10 : ℝ) ^ 12 ≤ 2 ^ 40).trans
      (dyadic_rpow_lower (by norm_num) hv (e := 40) (by norm_num))
  have hm := mul_le_mul_of_nonneg_right hlarge
    (Real.rpow_nonneg hv0.le (1 / 1000 : ℝ))
  rw [← Real.rpow_add hv0] at hm
  norm_num at hm ⊢
  linarith

theorem log_spectralConstant_le_log_small_power {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    Real.log spectralConstant ≤ (Real.log x) ^ (1 / 1000 : ℝ) := by
  have hC0 := Real.log_nonneg one_le_spectralConstant
  have hC : Real.log spectralConstant ≤ (2 : ℝ) ^ (3 * ClassicalDI.sieveDimension ^ 6 + 1) :=
    log_spectralConstant_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hc := common_scale_bound hx hC0 hC
  have hv := one_le_log_of_quarter_le hx
  have hlog : 0 ≤ Real.log (2 + Real.log x) := Real.log_nonneg (by linarith)
  have hcoef : (1 : ℝ) ≤ 2 ^ (ClassicalDI.sieveDimension ^ 8 + 4) := one_le_pow₀ (by norm_num)
  exact (le_add_of_nonneg_right hlog).trans
    ((le_mul_of_one_le_left (add_nonneg hC0 hlog) hcoef).trans hc)

theorem spectralConstant_le_tiny_power {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    spectralConstant ≤ x ^ (1 / 10 ^ 12 : ℝ) := by
  apply Real.le_rpow_of_log_le (pos_of_quarter_le hx)
  exact (log_spectralConstant_le_log_small_power hx).trans
    (small_power_le_tiny_linear (log_ge_two_pow_thousand hx))

theorem total_power_loss_lt :
    30 * ClassicalDI.spectralLoss +
      (1000 * ClassicalDI.spectralLoss + 150 / (10 : ℝ) ^ 18) + 1 / (10 : ℝ) ^ 12 <
      ClassicalDI.τ / 4 := by norm_num [ClassicalDI.spectralLoss, ClassicalDI.τ]

theorem relative_power_saving {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-ClassicalDI.τ / 2 + 30 * ClassicalDI.spectralLoss +
      (1000 * ClassicalDI.spectralLoss + 150 / (10 : ℝ) ^ 18) + 1 / (10 : ℝ) ^ 12) ≤
      x ^ (-ClassicalDI.τ / 4) := by
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [total_power_loss_lt])

theorem rpow_le_tau_mul {v a : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) (ha : a ≤ 1 / 2) :
    v ^ a ≤ ClassicalDI.τ * v := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < 2 ^ 1000).trans_le hv
  have hv1 : 1 ≤ v := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  have hs : (10000000 : ℝ) ≤ v ^ (1 / 2 : ℝ) :=
    (by norm_num : (10000000 : ℝ) ≤ 2 ^ 24).trans
      (dyadic_rpow_lower (by norm_num) hv (e := 24) (by norm_num))
  have hm := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hv0.le (1 / 2 : ℝ))
  rw [← Real.rpow_add hv0] at hm
  norm_num at hm
  have hp := Real.rpow_le_rpow_of_exponent_le hv1 ha
  norm_num [ClassicalDI.τ]
  linarith

theorem typeI_power_to_inner_error {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    Real.exp (-ClassicalDI.τ * v / 4) ≤ Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) := by
  apply Real.exp_le_exp.mpr
  linarith [rpow_le_tau_mul hv (a := 1 / 30) (by norm_num)]

theorem typeII_power_to_inner_error {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    Real.exp (-ClassicalDI.τ * v / 4) ≤ Real.exp (-(v ^ (1 / 16 : ℝ)) / 40) := by
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 2 ^ 1000).trans hv
  have hp := Real.rpow_nonneg hv0 (1 / 16 : ℝ)
  have hs : v ^ (1 / 16 : ℝ) ≤ ClassicalDI.τ * v :=
    rpow_le_tau_mul hv (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
  calc
    -ClassicalDI.τ * v / 4 ≤ -(v ^ (1 / 16 : ℝ)) / 4 := by linarith only [hs]
    _ ≤ -(v ^ (1 / 16 : ℝ)) / 40 := by linarith only [hp]

theorem separated_power_ratio {v a b : ℝ} {e : ℕ}
    (hv : (2 : ℝ) ^ 1000 ≤ v) (hab : b ≤ a)
    (he : (e : ℝ) ≤ 1000 * (a - b)) : (2 : ℝ) ^ e * v ^ b ≤ v ^ a := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < 2 ^ 1000).trans_le hv
  have hr := dyadic_rpow_lower (sub_nonneg.mpr hab) hv he
  have hm := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hv0.le b)
  rw [← Real.rpow_add hv0] at hm
  simpa only [sub_add_cancel] using hm

theorem typeI_box_family_payment {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    Real.exp (12 * v ^ (1 / 100 : ℝ)) * Real.exp (-(v ^ (1 / 30 : ℝ)) / 4) ≤
      Real.exp (-(v ^ (1 / 100 : ℝ)) / 4) := by
  have hr := separated_power_ratio hv (a := 1 / 30) (b := 1 / 100) (e := 6)
    (by norm_num) (by norm_num)
  norm_num at hr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 2 ^ 1000).trans hv
  linarith [Real.rpow_nonneg hv0 (1 / 100 : ℝ)]

theorem typeII_box_family_payment {v : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v) :
    Real.exp (12 * v ^ (1 / 100 : ℝ)) * Real.exp (-(v ^ (1 / 16 : ℝ)) / 40) ≤
      Real.exp (-(v ^ (1 / 100 : ℝ)) / 4) := by
  have hr := separated_power_ratio hv (a := 1 / 16) (b := 1 / 100) (e := 9)
    (by norm_num) (by norm_num)
  norm_num at hr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 2 ^ 1000).trans hv
  linarith [Real.rpow_nonneg hv0 (1 / 100 : ℝ)]

theorem normalized_root_decay_lt_one {v P : ℝ} (hv : (2 : ℝ) ^ 1000 ≤ v)
    (hP : 0 < P) (hlog : Real.log P ≤ v ^ (1 / 1000 : ℝ)) :
    P * Real.exp (-(v ^ (1 / 100 : ℝ)) / 4) < 1 := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < 2 ^ 1000).trans_le hv
  have hr := separated_power_ratio hv (a := 1 / 100) (b := 1 / 1000) (e := 3)
    (by norm_num) (by norm_num)
  norm_num at hr
  calc
    _ = Real.exp (Real.log P - v ^ (1 / 100 : ℝ) / 4) := by
      rw [show Real.log P - v ^ (1 / 100 : ℝ) / 4 =
        Real.log P + (-(v ^ (1 / 100 : ℝ)) / 4) by ring,
        Real.exp_add, Real.exp_log hP]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [Real.rpow_pos_of_pos hv0 (1 / 1000 : ℝ)])
    _ = 1 := Real.exp_zero

end Erdos287.ClassicalDI.Threshold
