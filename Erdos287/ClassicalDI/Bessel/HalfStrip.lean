import Erdos287.ClassicalDI.Bessel.FullOrder
import Erdos287.BesselOrder.GammaBounds

/-! Restriction of the native complex Bessel expansion to real orders. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselSeries Erdos287.BesselOrder
open scoped Topology

lemma norm_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) : ‖R x z‖ ≤ x ^ 2 :=
  norm_remainder_small hx hx' hz (by rw [norm_neg, norm_square_argument hx])

lemma hasDerivAt_R {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) :
    HasDerivAt (R x) (remainderDeriv (-((x : ℂ) / 2) ^ 2) z) z := by
  apply hasDerivAt_remainder (δ := 1 / 4) (by norm_num)
  · rw [norm_neg, norm_square_argument hx]
    have h := small_argument_sq hx hx'
    nlinarith
  · linarith

lemma norm_deriv_R_le {x : ℝ} {z : ℂ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z.re) : ‖deriv (R x) z‖ ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_R hx hx' hz).deriv]
  exact norm_remainderDeriv_small hx hx' hz (by rw [norm_neg, norm_square_argument hx])

lemma besselJ_eq {x : ℝ} {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    Complex.besselJ z x = ((x : ℂ) / 2) ^ z / Complex.Gamma (z + 1) * (1 + R x z) :=
  besselJ_eq_prefactor_mul_remainder (by linarith)

/-- The normalized remainder restricted to real orders. -/
def realR (x z : ℝ) : ℝ := (R x z).re

lemma conj_R (x z : ℝ) : starRingEnd ℂ (R x z) = R x z := by
  rw [R, remainder, Complex.conj_tsum]
  apply tsum_congr
  intro n
  have ht : starRingEnd ℂ (2 : ℂ) = 2 := by
    exact map_ofNat (starRingEnd ℂ) 2
  simp [term, orderProduct, ht]

lemma R_eq_ofReal (x z : ℝ) : R x z = (realR x z : ℂ) := by
  have h := congrArg Complex.im (conj_R x z)
  have hi : (R x z).im = 0 := by
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · simpa using hi

lemma abs_realR_le {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : |realR x z| ≤ x ^ 2 :=
  (Complex.abs_re_le_norm _).trans (norm_R_le hx hx' (by simpa using hz))

lemma hasDerivAt_realR {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    HasDerivAt (realR x) (deriv (R x) (z : ℂ)).re z := by
  have h := hasDerivAt_R hx hx' (z := (z : ℂ)) (by simpa using hz)
  change HasDerivAt (fun y : ℝ ↦ (R x (y : ℂ)).re) _ z
  rw [h.deriv]
  convert! h.real_of_complex using 1

lemma abs_deriv_realR_le {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : |deriv (realR x) z| ≤ 3 * x ^ 2 := by
  rw [(hasDerivAt_realR hx hx' hz).deriv]
  exact (Complex.abs_re_le_norm _).trans (norm_deriv_R_le hx hx' (by simpa using hz))

/-- The real value of the native ordinary Bessel function, in its exact Gamma normalization. -/
def J (x z : ℝ) : ℝ := (x / 2) ^ z / Real.Gamma (z + 1) * (1 + realR x z)

/-- This real expression equals mathlib's actual complex Bessel function. -/
lemma besselJ_eq_ofReal {x z : ℝ} (hx : 0 ≤ x) (hz : -(1 / 2 : ℝ) ≤ z) :
    Complex.besselJ z x = (J x z : ℂ) := by
  rw [besselJ_eq (by simpa using hz), R_eq_ofReal]
  have hpow := Complex.ofReal_cpow (show 0 ≤ x / 2 by positivity) z
  push_cast at hpow
  rw [← hpow]
  simp only [J, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one]
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]

lemma one_add_realR_pos {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : 0 < 1 + realR x z := by
  have h := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hsq := small_argument_sq hx hx'
  linarith

lemma J_pos {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : 0 < J x z :=
  mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)))
    (one_add_realR_pos hx.le hx' hz)

/-- A logarithmic expression for the actual positive real Bessel function. -/
def logJ (x z : ℝ) : ℝ :=
  z * Real.log (x / 2) - logGamma (z + 1) + Real.log (1 + realR x z)

lemma exp_logJ {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) : Real.exp (logJ x z) = J x z := by
  rw [logJ, Real.exp_add, Real.exp_sub, logGamma, Real.exp_log
    (Real.Gamma_pos_of_pos (by linarith)), Real.exp_log (one_add_realR_pos hx.le hx' hz)]
  rw [J, Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm z (Real.log (x / 2))]

/-- Differentiation of the actual order logarithm, with every analytic input proved. -/
lemma hasDerivAt_logJ {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    HasDerivAt (logJ x)
      (Real.log (x / 2) - psi (z + 1) + deriv (realR x) z / (1 + realR x z)) z := by
  have hr := (hasDerivAt_realR hx.le hx' hz)
  have hr' : HasDerivAt (realR x) (deriv (realR x) z) z := hr.differentiableAt.hasDerivAt
  have hg := (differentiableAt_logGamma (s := z + 1) (by linarith)).hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hl := ((hr'.const_add 1).log (one_add_realR_pos hx.le hx' hz).ne')
  change HasDerivAt (fun y : ℝ ↦ y * Real.log (x / 2) - logGamma (y + 1) +
    Real.log (1 + realR x y)) _ z
  convert! (((hasDerivAt_id z).mul_const (Real.log (x / 2))).sub hg).add hl using 1
  simp [psi]

end
end Erdos287.ClassicalDI.Bessel
