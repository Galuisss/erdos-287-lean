import Erdos287.ClassicalDI.Bessel.ExceptionalQuarter

namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open MeasureTheory Set Filter Erdos287.BesselTransform Erdos287.BesselOrder
open scoped Topology

lemma sameSignKernel_scaled_lower {Y x r : ℝ} (hx : 0 < x) (hx' : x ≤ 1/100)
    (hY : 1 ≤ Y) (hYx : Y*x ≤ 2) (hr : 0 < r) (hr' : r ≤ 1/4) :
    Y^(2*r)/16 ≤ -(sameSignKernel ((r : ℂ)*Complex.I) x).re := by
  rw [sameSignKernel_exceptional hx hr hr', Complex.ofReal_re]
  have hd := native_besselJ_order_difference_lower_scale hx hx' hr.le hr' (by linarith : 0 ≤ Y) hYx
  rw [besselJ_eq_ofReal hx.le (by linarith : -(1/2 : ℝ)≤ -2*r),
    besselJ_eq_ofReal hx.le (by linarith : -(1/2 : ℝ) ≤ 2*r)] at hd
  simp only [Complex.sub_re, Complex.ofReal_re] at hd
  have hs := sin_exceptional_pos hr hr'
  have hcoef : 0 < Real.pi/(2*Real.sin (Real.pi*r)) := by positivity
  have hc : (1/2 : ℝ) ≤ Real.pi/(2*Real.sin (Real.pi*r))*r := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.sin (Real.pi*r))).mpr
    nlinarith [Real.sin_le (show 0 ≤ Real.pi*r by positivity)]
  have hm := mul_le_mul_of_nonneg_left hd hcoef.le
  have hp := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (show 0 ≤ Y by linarith) (2*r))
  have hYp : 0 ≤ Y^(2*r) := Real.rpow_nonneg (by linarith) _
  nlinarith

lemma transform_lower_of_kernel {Y r C : ℝ} (g : LogTest Y) (hr : r≠0)
    (hg : ∀ u, 0 ≤ (g.profile u).re ∧ (g.profile u).im=0)
    (hmass : (∫ u : ℝ, (g.profile u).re)=1)
    (hk : ∀ u, g.profile u≠0 → C ≤ -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)).re) :
    C ≤ -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re := by
  have hi := integrable_sameSignKernel_nonzero g
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)
  calc
    C = ∫ u : ℝ, C*(g.profile u).re := by rw [integral_const_mul, hmass, mul_one]
    _ ≤ ∫ u : ℝ, -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re := by
      apply integral_mono (g.integrable.re.const_mul C) hi.re.neg
      intro u
      change C*(g.profile u).re ≤ -(sameSignKernel ((r : ℂ)*Complex.I) (Real.exp u)*g.profile u).re
      by_cases hu : g.profile u=0
      · simp only [hu, Complex.zero_re, mul_zero, neg_zero, le_refl]
      · have h := mul_le_mul_of_nonneg_right (hk u hu) (hg u).1
        simpa only [Complex.mul_re, (hg u).2, mul_zero, sub_zero, neg_mul] using h
    _ = _ := by
      rw [integral_neg, sameSignTransform_eq_logIntegral]
      exact congrArg Neg.neg (integral_re hi)

theorem sameSignTransform_exceptional_coercive {Y r : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ u, 0 ≤ (g.profile u).re ∧ (g.profile u).im=0)
    (hmass : (∫ u : ℝ, (g.profile u).re)=1)
    (hscale : ∀ u, g.profile u≠0 → Y*Real.exp u ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) :
    Y^(2*r)/16 ≤
      -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I) /
        (Real.cos (Real.pi*r) : ℂ)).re := by
  have hpositive {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) :
      Y^(2*r)/16 ≤
        -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I) /
          (Real.cos (Real.pi*r) : ℂ)).re := by
    have hlo := transform_lower_of_kernel g hr.ne' hg hmass (fun u hu =>
      sameSignKernel_scaled_lower (Real.exp_pos u) (g.window u hu).2.2 hY (hscale u hu) hr hr')
    have hc := cos_exceptional_pos hr.le hr'
    rw [Complex.div_ofReal_re, ← neg_div]
    apply hlo.trans
    apply (le_div_iff₀ hc).mpr
    have hT : 0 ≤ -(Erdos287.BesselTransform.sameSignTransform g.physical ((r : ℂ)*Complex.I)).re :=
      (by positivity : 0 ≤ Y^(2*r)/16).trans hlo
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi*r)) hT
  have hc : Continuous (fun r : Icc (0 : ℝ) (1/4) =>
      -(Erdos287.BesselTransform.sameSignTransform g.physical ((r.val : ℂ)*Complex.I) /
        (Real.cos (Real.pi*r.val) : ℂ)).re) := by
    exact Complex.continuous_re.comp (((continuous_sameSignTransform_exceptional g hY).div
      (by fun_prop) (fun r => Complex.ofReal_ne_zero.mpr (cos_exceptional_pos r.property.1 r.property.2).ne')).neg)
  let F : ℝ → ℝ := fun s =>
    -(Erdos287.BesselTransform.sameSignTransform g.physical
      (((clippedExceptionalOrder s).val : ℂ)*Complex.I) /
      (Real.cos (Real.pi*(clippedExceptionalOrder s).val) : ℂ)).re
  have hF : Continuous F := hc.comp clippedExceptionalOrder_continuous
  have hL : Continuous (fun s : ℝ => Y^(2*s)/16) := by
    exact ((Real.continuous_const_rpow (by linarith : Y≠0)).comp
      (continuous_const.mul continuous_id)).div_const 16
  have h : ∀ s ∈ closure (Ioc (0 : ℝ) (1/4)), Y^(2*s)/16 ≤ F s := by
    apply le_on_closure (s:=Ioc (0 : ℝ) (1/4)) _ hL.continuousOn hF.continuousOn
    intro s hs
    dsimp only [F]
    rw [clippedExceptionalOrder_coe hs.1.le hs.2]
    exact hpositive hs.1 hs.2
  rw [closure_Ioc (by norm_num : (0 : ℝ)≠1/4)] at h
  simpa only [F, clippedExceptionalOrder_coe hr hr'] using h r ⟨hr,hr'⟩

end
end Erdos287.ClassicalDI.Bessel
