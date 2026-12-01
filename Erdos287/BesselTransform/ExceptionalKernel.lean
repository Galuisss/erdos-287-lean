import Erdos287.BesselTransform.Basic

/-! Quantitative native Bessel order estimates for the exceptional transform upper bound. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder BesselSeries
open scoped Topology

lemma abs_logGamma_one_add {z : ℝ} (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    |logGamma (z + 1)| ≤ 3 * |z| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := logGamma) (C := 3)
    (s := Set.Icc (1 / 2 : ℝ) 2)
    (fun s hs ↦ differentiableAt_logGamma (by linarith [hs.1]))
    (fun s hs ↦ by simpa only [psi, Real.norm_eq_abs] using abs_psi_le_three hs.1 hs.2)
    (convex_Icc _ _) (by norm_num : (1 : ℝ) ∈ Set.Icc (1 / 2) 2)
    (show z + 1 ∈ Set.Icc (1 / 2) 2 by constructor <;> linarith)
  simpa [logGamma, Real.Gamma_one, Real.norm_eq_abs] using h

lemma inv_Gamma_one_add_le_three {z : ℝ} (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    (Real.Gamma (z + 1))⁻¹ ≤ 3 := by
  have hlog := (abs_le.mp (abs_logGamma_one_add hz hz')).1
  have haz : |z| ≤ (1 / 4 : ℝ) := abs_le.mpr ⟨hz, hz'⟩
  have hp : 0 < Real.Gamma (z + 1) := Real.Gamma_pos_of_pos (by linarith)
  have he : Real.exp (-1) ≤ Real.Gamma (z + 1) := by
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (by dsimp [logGamma] at hlog; linarith)
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-1)) he
  simp only [Real.exp_neg, one_div, inv_inv] at hi
  exact hi.trans Real.exp_one_lt_three.le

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
    (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) (hza : -a ≤ z) :
    J x z ≤ 6 * (2 / x) ^ a := by
  have hΓ := inv_Gamma_one_add_le_three hz hz'
  have hR := (abs_le.mp (abs_realR_le hx.le hx' hz)).2
  have hsq := small_argument_sq hx.le hx'
  have hp := rpow_order_le hx hx' hza
  rw [J, div_eq_mul_inv]
  calc
    _ ≤ ((2 / x) ^ a * 3) * 2 := by
      apply mul_le_mul
      · exact mul_le_mul hp hΓ
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
      · linarith
      · exact (one_add_realR_pos hx.le hx' hz).le
      · positivity
    _ = _ := by ring

lemma abs_remainder_logSlope_le_half {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) :
    |deriv (realR x) z / (1 + realR x z)| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (one_add_realR_pos hx hx' hz)]
  apply (div_le_iff₀ (one_add_realR_pos hx hx' hz)).mpr
  have hr := (abs_le.mp (abs_realR_le hx hx' hz)).1
  have hd := abs_deriv_realR_le hx hx' hz
  have hsq := small_argument_sq hx hx'
  nlinarith

lemma abs_deriv_logJ_le {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) ≤ z) (hz' : z ≤ 1 / 4) :
    |deriv (logJ x) z| ≤ Real.log (2 / x) + 4 := by
  rw [(hasDerivAt_logJ hx hx' hz).deriv]
  have hlog : |Real.log (x / 2)| = Real.log (2 / x) := by
    rw [abs_of_neg (lt_of_le_of_lt (log_argument_le_neg_four hx hx') (by norm_num))]
    rw [Real.log_div hx.ne' (by norm_num), Real.log_div (by norm_num) hx.ne']
    ring
  have hg := abs_psi_one_add_le_three hz hz'
  rw [add_comm 1 z] at hg
  calc
    _ ≤ |Real.log (x / 2)| + |psi (z + 1)| +
        |deriv (realR x) z / (1 + realR x z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by rw [hlog]; linarith [abs_remainder_logSlope_le_half hx.le hx' hz]

lemma hasDerivAt_J {x z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) < z) :
    HasDerivAt (J x) (J x z * deriv (logJ x) z) z := by
  have hd := (hasDerivAt_logJ hx hx' hz.le).differentiableAt.hasDerivAt.exp
  rw [exp_logJ hx hx' hz.le] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with y hy
  exact (exp_logJ hx hx' hy.le).symm

lemma abs_deriv_J_le {x a z : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) < z) (hz' : z ≤ 1 / 4) (hza : -a ≤ z) :
    |deriv (J x) z| ≤ 6 * (2 / x) ^ a * (Real.log (2 / x) + 4) := by
  rw [(hasDerivAt_J hx hx' hz).deriv, abs_mul, abs_of_pos (J_pos hx hx' hz.le)]
  exact mul_le_mul (J_le_power hx hx' hz.le hz' hza)
    (abs_deriv_logJ_le hx hx' hz.le hz') (abs_nonneg _) (by positivity)

/-- Opposite-order cancellation retains its factor of `r` in the exact Bessel difference. -/
theorem abs_J_order_difference_upper {x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    |J x (-2 * r) - J x (2 * r)| ≤
      24 * r * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := J x)
    (C := 6 * (2 / x) ^ (2 * r) * (Real.log (2 / x) + 4))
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
end Erdos287.BesselTransform
