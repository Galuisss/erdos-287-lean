import Erdos287.KuznetsovRadial.SameSignSourceHolomorphy
import Erdos287.KuznetsovRadial.SameSignOrderQuotient
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Analytic continuation of the native DI source identity throughout the order strip. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma sin_orderHalf_ne_zero {ν : ℂ} (hν : ν ∈ nativeSourceOrderStrip) (hne : ν ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * ν / 2) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : ν = 2 * (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination 2 * hk
  have hr : ν.re = 2 * (k : ℝ) := by
    simpa [Complex.mul_re] using congrArg Complex.re he
  change |ν.re| < 1 at hν
  have hb := abs_lt.mp hν
  have hkl : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hb.1])
  have hku : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [hb.2])
  have hk0 : k = 0 := by omega
  apply hne
  simpa only [hk0, Int.cast_zero, mul_zero] using he

theorem complexOrderSource_cross_identity {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {ν : ℂ} (hν : ν ∈ nativeSourceOrderStrip) :
    (Real.pi : ℂ) * (besselIntegral g ν - besselIntegral g (-ν)) =
      -2 * Complex.sin ((Real.pi : ℂ) * ν / 2) * complexOrderSource g ν := by
  let F : ℂ → ℂ := fun w =>
    (Real.pi : ℂ) * (besselIntegral g w - besselIntegral g (-w))
  let G : ℂ → ℂ := fun w =>
    -2 * Complex.sin ((Real.pi : ℂ) * w / 2) * complexOrderSource g w
  have hF : AnalyticOnNhd ℂ F nativeSourceOrderStrip := by
    intro w hw
    exact analyticAt_const.mul ((analyticAt_besselIntegral_order g w).sub
      ((analyticAt_besselIntegral_order g (-w)).comp analyticAt_id.neg))
  have hG : AnalyticOnNhd ℂ G nativeSourceOrderStrip := by
    intro w hw
    exact (show AnalyticAt ℂ (fun z : ℂ =>
      -2 * Complex.sin ((Real.pi : ℂ) * z / 2)) w by fun_prop).mul
        (analyticOnNhd_complexOrderSource g hY w hw)
  have hI : Complex.I ∈ nativeSourceOrderStrip := by
    change |Complex.I.re| < 1
    norm_num
  have hIold : Complex.I ∈ BesselConnection.orderStrip := by
    change -(1 / 2 : ℝ) < Complex.I.re ∧ Complex.I.re < 1 / 2
    norm_num
  have hIsin : Complex.sin ((Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simpa only [Complex.ofReal_one, one_mul] using
      BesselConnection.sin_pi_imag_ne_zero (t := 1) (by norm_num)
  have hsincont : Continuous (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w)) := by
    fun_prop
  have hFG : F =ᶠ[𝓝 Complex.I] G := by
    filter_upwards [BesselConnection.isOpen_orderStrip.mem_nhds hIold,
      eventually_ne_nhds Complex.I_ne_zero,
      hsincont.continuousAt.eventually_ne hIsin] with w hw hw0 hwsin
    have hwstrip : w ∈ nativeSourceOrderStrip := by
      change |w.re| < 1
      apply abs_lt.mpr
      change -(1 / 2 : ℝ) < w.re ∧ w.re < 1 / 2 at hw
      constructor <;> linarith [hw.1, hw.2]
    have hhalf := sin_orderHalf_ne_zero hwstrip hw0
    have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have ht : w / (2 * Complex.I) ≠ 0 := div_ne_zero hw0 htwo
    have hp : 2 * Complex.I * (w / (2 * Complex.I)) = w := by field_simp
    have hsource := sameSignTransform_eq_neg_complexOrderSource g hY ht
      (by rwa [hp]) (by rwa [hp])
    rw [hp, sameSignTransform_eq_orderQuotient g hw0] at hsource
    change (Real.pi : ℂ) * (besselIntegral g w - besselIntegral g (-w)) =
      -2 * Complex.sin ((Real.pi : ℂ) * w / 2) * complexOrderSource g w
    field_simp [hhalf] at hsource
    linear_combination hsource
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG
    isPreconnected_nativeSourceOrderStrip hI hFG hν

theorem sameSignTransform_eq_neg_complexOrderSource_fullStrip {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ nativeSourceOrderStrip) :
    sameSignTransform g.physical t = -complexOrderSource g (2 * Complex.I * t) := by
  have htwo : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hn : 2 * Complex.I * t ≠ 0 := mul_ne_zero htwo ht
  have hs := sin_orderHalf_ne_zero hν hn
  have hc := complexOrderSource_cross_identity g hY hν
  have hq := sameSignTransform_eq_orderQuotient g hn
  have hp : (2 * Complex.I * t) / (2 * Complex.I) = t := by field_simp
  rw [hp] at hq
  rw [hq]
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hs)).2
  linear_combination hc

end

end Erdos287.KuznetsovRadial
