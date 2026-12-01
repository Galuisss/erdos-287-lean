import Erdos287.ClassicalDI.Bessel.HalfStrip
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A positive quantitative difference between the actual Bessel functions of opposite order. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselSeries Erdos287.BesselOrder
open scoped Topology

lemma log_argument_le_neg_four {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Real.log (x / 2) ≤ -4 := by
  have he : Real.exp 4 ≤ (200 : ℝ) := by
    calc
      Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ 200 := by norm_num
  have hq : (200 : ℝ) ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
  have hl := Real.log_le_log (Real.exp_pos 4) (he.trans hq)
  rw [Real.log_exp] at hl
  rw [Real.log_div (by norm_num) hx.ne'] at hl
  rw [Real.log_div hx.ne' (by norm_num)]
  linarith

lemma remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : deriv (realR x) z / (1 + realR x z) ≤ 1 / 2 := by
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := (abs_le.mp (abs_deriv_realR_le hx hx' hz)).2
  have hsq := small_argument_sq hx hx'
  nlinarith

/-- A uniform decrease of the logarithm in the real order. -/
theorem deriv_logJ_le_neg_half {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) : deriv (logJ x) z ≤ -(1 / 2 : ℝ) := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hl := log_argument_le_neg_four hx hx'
  have hg := (abs_le.mp (abs_psi_le_three (by linarith : (1 / 2 : ℝ) ≤ 1 + z) (by linarith : 1 + z ≤ 2))).1
  have hr := remainder_logSlope_le_half hx.le hx' hz
  rw [add_comm 1 z] at hg
  linarith

lemma antitoneOn_logJ_add_half {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    AntitoneOn (fun z : ℝ ↦ logJ x z + z / 2) (Set.Icc (-(1 / 2)) (1 / 2)) := by
  let D : Set ℝ := Set.Icc (-(1 / 2)) (1 / 2)
  have hd : ∀ z ∈ D, HasDerivAt (fun z : ℝ ↦ logJ x z + z / 2)
      (deriv (logJ x) z + 1 / 2) z := by
    intro z hz
    have hlog := (hasDerivAt_logJ hx hx' hz.1).differentiableAt.hasDerivAt
    convert! hlog.add ((hasDerivAt_id z).div_const 2) using 1
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt)
  intro z hz
  have h := deriv_logJ_le_neg_half hx hx' (interior_subset hz).1 (interior_subset hz).2
  linarith

/-- Moving the order from `−2r` to `2r` loses at least the factor `exp(−2r)`. -/
theorem J_order_comparison {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    J x (2 * r) ≤ Real.exp (-2 * r) * J x (-2 * r) := by
  have hlo : -(1 / 2 : ℝ) ≤ -2 * r := by linarith
  have hhi : 2 * r ≤ (1 / 2 : ℝ) := by linarith
  have h := antitoneOn_logJ_add_half hx hx'
    (show -2 * r ∈ Set.Icc (-(1 / 2)) (1 / 2) from ⟨hlo, by linarith⟩)
    (show 2 * r ∈ Set.Icc (-(1 / 2)) (1 / 2) from ⟨by linarith, hhi⟩)
    (by linarith : -2 * r ≤ 2 * r)
  have hexp := Real.exp_le_exp.mpr (show logJ x (2 * r) ≤ -2 * r + logJ x (-2 * r) by linarith)
  rw [Real.exp_add, exp_logJ hx hx' (by linarith), exp_logJ hx hx' hlo] at hexp
  exact hexp

lemma J_negative_order_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) / 4 ≤ J x (-2 * r) := by
  have hz : -(1 / 2 : ℝ) ≤ -2 * r := by linarith
  have hg : Real.Gamma (-2 * r + 1) ≤ 2 := Gamma_le_two (by linarith) (by linarith)
  have hgp : 0 < Real.Gamma (-2 * r + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrlo := (abs_le.mp (abs_realR_le hx.le hx' hz)).1
  have hsq := small_argument_sq hx.le hx'
  have hpow : (x / 2) ^ (-2 * r) = (2 / x) ^ (2 * r) := by
    rw [show -2 * r = -(2 * r) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [J, hpow]
  have hp : 0 < (2 / x) ^ (2 * r) := Real.rpow_pos_of_pos (by positivity) _
  calc
    (2 / x) ^ (2 * r) / 4 = ((2 / x) ^ (2 * r) / 2) * (1 / 2) := by ring
    _ ≤ (2 / x) ^ (2 * r) / Real.Gamma (-2 * r + 1) * (1 + realR x (-2 * r)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left hp.le hgp hg
      · linarith
      · norm_num
      · positivity

/-- An explicit positive lower bound for opposite real orders of the native Bessel function. -/
theorem J_order_difference_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) * (1 - Real.exp (-2 * r)) / 4 ≤
      J x (-2 * r) - J x (2 * r) := by
  have hcomp := J_order_comparison hx hx' hr hr'
  have hlo := J_negative_order_lower hx hx' hr hr'
  have he : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr he)
  nlinarith

lemma one_sub_exp_neg_two_mul_ge {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    r ≤ 1 - Real.exp (-2 * r) := by
  have he := Real.add_one_le_exp (2 * r)
  have hp : 0 < 1 + 2 * r := by linarith
  have hi : Real.exp (-2 * r) ≤ 1 / (1 + 2 * r) := by
    rw [show -2 * r = -(2 * r) by ring, Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le hp
    linarith
  have hq : 1 / (1 + 2 * r) ≤ 1 - r := (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

/-- A linear-in-order lower bound, with the full small-argument power. -/
theorem J_order_difference_lower_linear {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    r * (2 / x) ^ (2 * r) / 4 ≤ J x (-2 * r) - J x (2 * r) := by
  have h := J_order_difference_lower hx hx' hr hr'
  have hp : 0 < (2 / x) ^ (2 * r) := Real.rpow_pos_of_pos (by positivity) _
  have hm := mul_le_mul_of_nonneg_left (one_sub_exp_neg_two_mul_ge hr hr') hp.le
  nlinarith

/-- The difference estimate stated directly for mathlib's native `Complex.besselJ`. -/
theorem native_besselJ_order_difference_lower {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (2 / x) ^ (2 * r) * (1 - Real.exp (-2 * r)) / 4 ≤
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  simpa using J_order_difference_lower hx hx' hr hr'

/-- The source scale lower bound applies whenever `Yx ≤ 2`. -/
theorem native_besselJ_order_difference_lower_scale {x r Y : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hY : 0 ≤ Y) (hYx : Y * x ≤ 2) :
    r * Y ^ (2 * r) / 4 ≤
      (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  have hp : Y ^ (2 * r) ≤ (2 / x) ^ (2 * r) :=
    Real.rpow_le_rpow hY ((le_div_iff₀ hx).mpr hYx) (by positivity)
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  have h := J_order_difference_lower_linear hx hx' hr hr'
  have hm := mul_le_mul_of_nonneg_left hp hr
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

/-- Uniform positivity of the native opposite-order Bessel difference on the exceptional range. -/
theorem native_besselJ_order_difference_pos {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    0 < (Complex.besselJ (-2 * r : ℝ) x - Complex.besselJ (2 * r : ℝ) x).re := by
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ -2 * r),
    besselJ_eq_ofReal hx.le (by linarith : -(1 / 2 : ℝ) ≤ 2 * r)]
  simp only [Complex.sub_re, Complex.ofReal_re]
  exact lt_of_lt_of_le (by positivity : 0 < r * (2 / x) ^ (2 * r) / 4)
    (J_order_difference_lower_linear hx hx' hr.le hr')

end
end Erdos287.ClassicalDI.Bessel
