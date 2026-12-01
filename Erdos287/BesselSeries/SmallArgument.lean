import Erdos287.BesselSeries.Native

/-! The exact source bounds `|R_z(x)| ≤ x²` and `|∂z R_z(x)| ≤ 3x²`. -/

namespace Erdos287.BesselSeries

noncomputable section

/-- The normalized remainder of the ordinary Bessel function `J_z(x)`. -/
def R (x : ℝ) (z : ℂ) : ℂ := remainder (-((x : ℂ) / 2) ^ 2) z

/-- The normalized remainder of the modified Bessel function `I_z(x)`. -/
def RI (x : ℝ) (z : ℂ) : ℂ := remainder (((x : ℂ) / 2) ^ 2) z

lemma norm_square_argument {x : ℝ} (hx : 0 ≤ x) :
    ‖((x : ℂ) / 2) ^ 2‖ = x ^ 2 / 4 := by
  simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  ring

lemma small_argument_sq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100) :
    x ^ 2 ≤ 1 / 10000 := by nlinarith

lemma small_argument_norm {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100) :
    4 * ‖((x : ℂ) / 2) ^ 2‖ < 1 := by
  rw [norm_square_argument hx]
  nlinarith [small_argument_sq hx hx']

lemma norm_remainder_small {x : ℝ} {w z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) (hw : ‖w‖ = x ^ 2 / 4) :
    ‖remainder w z‖ ≤ x ^ 2 := by
  have hsq := small_argument_sq hx hx'
  have hw' : 2 * ‖w‖ < 1 := by rw [hw]; nlinarith
  have h := norm_remainder_le hz hw'
  rw [hw] at h
  refine h.trans ((div_le_iff₀ (by nlinarith : 0 < 1 - 2 * (x ^ 2 / 4))).mpr ?_)
  have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - x ^ 2 by linarith)
  nlinarith

lemma norm_remainderDeriv_small {x : ℝ} {w z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) (hw : ‖w‖ = x ^ 2 / 4) :
    ‖remainderDeriv w z‖ ≤ 3 * x ^ 2 := by
  have hsq := small_argument_sq hx hx'
  have hw' : 4 * ‖w‖ < 1 := by rw [hw]; nlinarith
  have h := norm_remainderDeriv_le hz hw'
  rw [hw] at h
  refine h.trans ((div_le_iff₀ (by nlinarith : 0 < 1 - 4 * (x ^ 2 / 4))).mpr ?_)
  have hm := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 / 3 - x ^ 2 by linarith)
  nlinarith

/-- The ordinary Bessel remainder has the exact source bound, for complex orders. -/
theorem norm_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : ‖R x z‖ ≤ x ^ 2 := by
  exact norm_remainder_small hx hx' (by linarith) (by rw [norm_neg, norm_square_argument hx])

theorem norm_RI_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : ‖RI x z‖ ≤ x ^ 2 :=
  norm_remainder_small hx hx' (by linarith) (norm_square_argument hx)

/-- The differentiated series is the derivative of `R` in its order. -/
theorem hasDerivAt_R {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) :
    HasDerivAt (R x) (remainderDeriv (-((x : ℂ) / 2) ^ 2) z) z := by
  apply hasDerivAt_remainder
  · simpa only [norm_neg] using small_argument_norm hx hx'
  · change -(1 / 2 : ℝ) < z.re
    linarith

theorem hasDerivAt_RI {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) :
    HasDerivAt (RI x) (remainderDeriv (((x : ℂ) / 2) ^ 2) z) z := by
  apply hasDerivAt_remainder (small_argument_norm hx hx')
  change -(1 / 2 : ℝ) < z.re
  linarith

/-- The source's order derivative estimate for the true Bessel remainder. -/
theorem norm_deriv_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : ‖deriv (R x) z‖ ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_R hx hx' hz).deriv]
  exact norm_remainderDeriv_small hx hx' (by linarith)
    (by rw [norm_neg, norm_square_argument hx])

theorem norm_deriv_RI_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : ‖deriv (RI x) z‖ ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_RI hx hx' hz).deriv]
  exact norm_remainderDeriv_small hx hx' (by linarith) (norm_square_argument hx)

theorem analyticAt_R {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : AnalyticAt ℂ (R x) z := by
  apply analyticOnNhd_remainder (w := -((x : ℂ) / 2) ^ 2)
    (by simpa only [norm_neg] using small_argument_norm hx hx')
  change -(1 / 2 : ℝ) < z.re
  linarith

theorem analyticAt_RI {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z.re) : AnalyticAt ℂ (RI x) z := by
  apply analyticOnNhd_remainder (small_argument_norm hx hx')
  change -(1 / 2 : ℝ) < z.re
  linarith

/-- The source expansion, with mathlib's actual `J` and `Gamma`. -/
theorem besselJ_eq {x : ℝ} {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) :
    Complex.besselJ z x = ((x : ℂ) / 2) ^ z / Complex.Gamma (z + 1) * (1 + R x z) :=
  besselJ_eq_prefactor_mul_remainder (by linarith)

theorem I_eq {x : ℝ} {z : ℂ} (hz : -(1 / 4 : ℝ) ≤ z.re) :
    I z x = ((x : ℂ) / 2) ^ z / Complex.Gamma (z + 1) * (1 + RI x z) :=
  I_eq_prefactor_mul_remainder (by linarith)

end
end Erdos287.BesselSeries
