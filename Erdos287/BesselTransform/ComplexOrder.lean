import Erdos287.BesselTransform.GammaFactor
import Erdos287.BesselTransform.Kernel

/-! Explicit derivatives of the actual native Bessel function in a small imaginary-order strip. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries
open scoped Topology

/-- The already-proved native Bessel normalization, viewed as an order function. -/
def orderJ (x : ℝ) (z : ℂ) : ℂ :=
  ((x : ℂ) / 2) ^ z * (Complex.Gamma (z + 1))⁻¹ * (1 + R x z)

def gammaInverseDeriv (z : ℂ) : ℂ :=
  -deriv Complex.Gamma (z + 1) / Complex.Gamma (z + 1) ^ 2

def orderJDeriv (x : ℝ) (z : ℂ) : ℂ :=
  (Complex.log ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ z * (Complex.Gamma (z + 1))⁻¹ +
    ((x : ℂ) / 2) ^ z * gammaInverseDeriv z) * (1 + R x z) +
      (((x : ℂ) / 2) ^ z * (Complex.Gamma (z + 1))⁻¹) * deriv (R x) z

lemma hasDerivAt_orderJ {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) : HasDerivAt (orderJ x) (orderJDeriv x z) z := by
  have hbase : (x : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hx.ne') (by norm_num)
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (x : ℂ) / 2) (y := z)
    (Or.inl hbase)).hasDerivAt
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos (s := z + 1) (by simp [hz])).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hΓ0 : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hz])
  have hR := (hasDerivAt_R hx.le hx' (by rw [hz]; norm_num)).differentiableAt.hasDerivAt
  have hd := ((hp.mul (hΓ.inv hΓ0)).mul (hR.const_add 1))
  change HasDerivAt (fun w : ℂ ↦ ((x : ℂ) / 2) ^ w * (Complex.Gamma (w + 1))⁻¹ * (1 + R x w)) _ z
  convert! hd using 1
  simp only [orderJDeriv, gammaInverseDeriv, mul_one, Function.comp_apply, id_eq,
    Pi.mul_apply, Pi.inv_apply]
  ring

lemma besselJ_eq_orderJ {x : ℝ} {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) :
    Complex.besselJ z x = orderJ x z := by
  rw [besselJ_eq hz]
  rfl

lemma hasDerivAt_native_besselJ_order {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) : HasDerivAt (fun z : ℂ ↦ Complex.besselJ z x) (orderJDeriv x z) z := by
  apply (hasDerivAt_orderJ hx hx' hz).congr_of_eventuallyEq
  have hs : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hs.mem_nhds (show -(1 / 4 : ℝ) < z.re by rw [hz]; norm_num)] with w hw
  exact besselJ_eq_orderJ hw.le

lemma norm_gammaInverseDeriv_le {z : ℂ} (hz : z.re = 0) (hzi : |z.im| ≤ 2) :
    ‖gammaInverseDeriv z‖ ≤ 8 * Real.exp 8 := by
  have hez : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
  have hg : ‖deriv Complex.Gamma (z + 1)‖ ≤ 8 := by
    rw [hez, add_comm _ 1]
    exact norm_deriv_Gamma_one_add_imag_le_eight _
  have hi : ‖Complex.Gamma (z + 1)‖⁻¹ ≤ Real.exp 4 := by
    rw [hez, add_comm _ 1]
    exact inv_norm_Gamma_one_add_imag_le_exp_four hzi
  rw [gammaInverseDeriv, norm_div, norm_neg, norm_pow, div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ 8 * (Real.exp 4) ^ 2 :=
      mul_le_mul hg (pow_le_pow_left₀ (by positivity) hi 2) (by positivity) (by norm_num)
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

lemma norm_log_argument {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    ‖Complex.log ((x : ℂ) / 2)‖ = Real.log (2 / x) := by
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (lt_of_le_of_lt (log_argument_le_neg_four hx hx') (by norm_num))]
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div (by norm_num) hx.ne']
  ring

lemma nineteen_exp_eight_le_exp_twenty : (19 : ℝ) * Real.exp 8 ≤ Real.exp 20 := by
  have he : (19 : ℝ) ≤ Real.exp 12 := by
    have h := Real.add_one_le_exp (6 : ℝ)
    rw [show (12 : ℝ) = 6 + 6 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 12 * Real.exp 8 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

/-- The explicit small-imaginary-order derivative estimate used to remove the DI zero. -/
theorem norm_orderJDeriv_le {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) (hzi : |z.im| ≤ 2) :
    ‖orderJDeriv x z‖ ≤ Real.exp 20 * (Real.log (2 / x) + 1) := by
  let L := Real.log (2 / x)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith))
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hi : ‖(Complex.Gamma (z + 1))⁻¹‖ ≤ Real.exp 4 := by
    have hez : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
    rw [norm_inv, hez, add_comm _ 1]
    exact inv_norm_Gamma_one_add_imag_le_exp_four hzi
  have hg := norm_gammaInverseDeriv_le hz hzi
  have hR : ‖1 + R x z‖ ≤ 2 := by
    have h := (norm_add_le (1 : ℂ) (R x z)).trans
      (add_le_add le_rfl (norm_R_le hx.le hx' (by rw [hz]; norm_num)))
    norm_num only [norm_one] at h
    have hsq := small_argument_sq hx.le hx'
    linarith
  have hDR : ‖deriv (R x) z‖ ≤ 3 := by
    have h := norm_deriv_R_le hx.le hx' (z := z) (by rw [hz]; norm_num)
    have hsq := small_argument_sq hx.le hx'
    linarith
  have hA : ‖Complex.log ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ z *
      (Complex.Gamma (z + 1))⁻¹ + ((x : ℂ) / 2) ^ z * gammaInverseDeriv z‖ ≤
      L * Real.exp 4 + 8 * Real.exp 8 := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, hp, mul_one, one_mul]
    rw [norm_log_argument hx hx']
    exact add_le_add (mul_le_mul_of_nonneg_left hi hL) hg
  have hd : ‖orderJDeriv x z‖ ≤ (L * Real.exp 4 + 8 * Real.exp 8) * 2 + Real.exp 4 * 3 := by
    unfold orderJDeriv
    apply (norm_add_le _ _).trans
    simp only [norm_mul, hp, one_mul]
    exact add_le_add (mul_le_mul hA hR (norm_nonneg _) (by positivity))
      (mul_le_mul hi hDR (norm_nonneg _) (Real.exp_pos _).le)
  have he : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
  calc
    _ ≤ (L * Real.exp 4 + 8 * Real.exp 8) * 2 + Real.exp 4 * 3 := hd
    _ ≤ (2 * L + 19) * Real.exp 8 := by nlinarith [mul_le_mul_of_nonneg_left he hL]
    _ ≤ (19 * Real.exp 8) * (L + 1) := by nlinarith [Real.exp_pos 8]
    _ ≤ _ := mul_le_mul_of_nonneg_right nineteen_exp_eight_le_exp_twenty (by linarith)

end
end Erdos287.BesselTransform
