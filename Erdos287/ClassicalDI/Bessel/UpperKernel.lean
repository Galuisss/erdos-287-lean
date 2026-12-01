import Erdos287.ClassicalDI.Bessel.Difference
import Erdos287.BesselTransform.Basic

/-! Quantitative native Bessel order estimates for the exceptional transform upper bound. -/

namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open Erdos287.BesselOrder Erdos287.BesselSeries
open scoped Topology

lemma abs_logGamma_one_add {z : ℝ} (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) :
    |logGamma (z + 1)| ≤ 3 * |z| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := logGamma) (C := 3)
    (s := Set.Icc (1 / 2 : ℝ) 2)
    (fun s hs ↦ differentiableAt_logGamma (by linarith [hs.1]))
    (fun s hs ↦ by simpa only [psi, Real.norm_eq_abs] using abs_psi_le_three hs.1 hs.2)
    (convex_Icc _ _) (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2) 2)
    (show z + 1 ∈ Set.Icc (1 / 2) 2 by constructor <;> linarith)
  simpa [logGamma, Real.Gamma_one, Real.norm_eq_abs] using h

lemma inv_Gamma_one_add_le_nine {z : ℝ} (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) :
    (Real.Gamma (z + 1))⁻¹ ≤ 9 := by
  have hlog := (abs_le.mp (abs_logGamma_one_add hz hz')).1
  have haz : |z| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨hz, hz'⟩
  have hp : 0 < Real.Gamma (z + 1) := Real.Gamma_pos_of_pos (by linarith)
  have he : Real.exp (-2) ≤ Real.Gamma (z + 1) := by
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by dsimp [logGamma] at hlog; linarith)
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-2)) he
  simp only [Real.exp_neg, one_div, inv_inv] at hi
  have he : Real.exp (2 : ℝ) ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  exact hi.trans he

lemma rpow_order_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) (hz : -a ≤ z) :
    (x / 2) ^ z ≤ (2 / x) ^ a := by
  have hp : 0 < x / 2 := by positivity
  have hb : 1 ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
  have he : (x / 2) ^ z = (2 / x) ^ (-z) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

lemma J_le_power {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) (hza : -a ≤ z) :
    J x z ≤ 18 * (2 / x) ^ a := by
  have hΓ := inv_Gamma_one_add_le_nine hz hz'
  have hR := (abs_le.mp (abs_realR_le hx.le hx' hz)).2
  have hsq := small_argument_sq hx.le hx'
  have hp := rpow_order_le hx hx' hza
  rw [J, div_eq_mul_inv]
  calc
    _ ≤ ((2 / x) ^ a * 9) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul hp hΓ
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
      · linarith
      · exact (one_add_realR_pos hx.le hx' hz).le
      · positivity
    _ = _ := by ring

lemma abs_remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    |deriv (realR x) z / (1 + realR x z)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (one_add_realR_pos hx hx' hz)]
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := abs_deriv_realR_le hx hx' hz
  have hsq := small_argument_sq hx hx'
  nlinarith

lemma abs_deriv_logJ_le {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) :
    |deriv (logJ x) z| ≤ Real.log (2 / x) + 4 := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hlog : |Real.log (x / 2)| = Real.log (2 / x) := by
    rw [abs_of_neg (lt_of_le_of_lt (log_argument_le_neg_four hx hx') (by norm_num))]
    rw [Real.log_div hx.ne' (by norm_num), Real.log_div (by norm_num) hx.ne']
    ring
  have hg := abs_psi_le_three (by linarith : (1 / 2 : ℝ) ≤ 1 + z) (by linarith : 1 + z ≤ 2)
  rw [add_comm 1 z] at hg
  calc
    _ ≤ |Real.log (x / 2)| + |psi (z + 1)| +
        |deriv (realR x) z / (1 + realR x z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by rw [hlog]; linarith [abs_remainder_logSlope_le_half hx.le hx' hz]

lemma hasDerivAt_J {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) :
    HasDerivAt (J x) (J x z * deriv (logJ x) z) z := by
  have hp := (Real.hasStrictDerivAt_const_rpow (show 0 < x / 2 by positivity) z).hasDerivAt
  have hΓ := (Real.differentiableAt_Gamma (s := z + 1) (fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
  have hr := (hasDerivAt_realR hx.le hx' hz).differentiableAt.hasDerivAt
  have hΓ0 := (Real.Gamma_pos_of_pos (show 0 < z + 1 by linarith)).ne'
  have hR0 := (one_add_realR_pos hx.le hx' hz).ne'
  convert! (hp.div hΓ hΓ0).mul (hr.const_add 1) using 1
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  simp only [J, psi_eq (show 0 < z + 1 by linarith), Function.comp_apply, id_eq, Pi.div_apply]
  field_simp [hΓ0, hR0]
  <;> ring

lemma abs_deriv_J_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 2 : ℝ) ≤ z) (hz' : z ≤ 1 / 2) (hza : -a ≤ z) :
    |deriv (J x) z| ≤ 18 * (2 / x) ^ a * (Real.log (2 / x) + 4) := by
  rw [(hasDerivAt_J hx hx' hz).deriv, abs_mul, abs_of_pos (J_pos hx hx' hz)]
  exact mul_le_mul (J_le_power hx hx' hz hz' hza)
    (abs_deriv_logJ_le hx hx' hz hz') (abs_nonneg _) (by positivity)

/-- Opposite-order cancellation retains its factor of `r` in the exact Bessel difference. -/
theorem abs_J_order_difference_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    |J x (-2 * r) - J x (2 * r)| ≤
      72 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := J x)
    (C := 18 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4))
    (s := Set.Icc (-2 * r) (2 * r))
    (fun z hz ↦ (hasDerivAt_J hx hx' (by linarith [hz.1])).differentiableAt)
    (fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using abs_deriv_J_le hx hx'
        (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.1]))
    (convex_Icc _ _) (by constructor <;> linarith : -2 * r ∈ Set.Icc (-2 * r) (2 * r))
    (by constructor <;> linarith : 2 * r ∈ Set.Icc (-2 * r) (2 * r))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * r - -2 * r)] at h
  rw [abs_sub_comm]
  nlinarith

end
end Erdos287.ClassicalDI.Bessel
