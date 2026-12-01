import Erdos287.KuznetsovRadial.SameSignKBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The concrete native K continuation is analytic up to the two imaginary argument boundaries. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform BesselSeries
open scoped Topology

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

lemma analyticAt_nativeI_argument (ν : ℂ) {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (I ν) z := by
  have harg : AnalyticAt ℂ (fun w : ℂ => w / 2) z := analyticAt_id.div_const
  have hp := harg.cpow (analyticAt_const (v := ν)) hz
  have hsq : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ 2) z := harg.pow 2
  have hHg : AnalyticAt ℂ (fun w : ℂ => Complex.regularizedHGFun 0 {ν + 1} w) ((z / 2) ^ 2) :=
    Complex.analyticAt_regularizedHGFun_of_card_le (a := 0) (b := {ν + 1}) (by simp) _
  have hF : AnalyticAt ℂ (fun w : ℂ => Complex.regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2)) z :=
    hHg.comp (f := fun w : ℂ => (w / 2) ^ 2) (x := z) hsq
  exact hp.mul hF

theorem analyticAt_nativeKContinuation_argument (ν : ℂ) {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    AnalyticAt ℂ (nativeKContinuation ν) z := by
  exact analyticAt_const.mul ((analyticAt_nativeI_argument (-ν) hz).sub (analyticAt_nativeI_argument ν hz))

lemma imaginary_positive_half_mem_slitPlane {x : ℝ} (hx : 0 < x) :
    (Complex.I * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((Complex.I * (x : ℂ)) / 2).im = x / 2 := by simp [div_eq_mul_inv]
  rw [he]
  exact ne_of_gt (by positivity)

lemma imaginary_negative_half_mem_slitPlane {x : ℝ} (hx : 0 < x) :
    (-Complex.I * (x : ℂ)) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  have he : ((-Complex.I * (x : ℂ)) / 2).im = -(x / 2) := by simp [div_eq_mul_inv]
  rw [he]
  exact neg_ne_zero.mpr (ne_of_gt (by positivity))

/-- Actual approach to the positive imaginary argument boundary of the native K continuation. -/
theorem nativeKContinuation_tendsto_positive_boundary (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => nativeKContinuation ν (((ε : ℂ) + Complex.I) * (x : ℂ)))
      (𝓝 (0 : ℝ)) (𝓝 (nativeKContinuation ν (Complex.I * (x : ℂ)))) := by
  have hk := (analyticAt_nativeKContinuation_argument ν (imaginary_positive_half_mem_slitPlane hx)).continuousAt.tendsto
  have ha : Tendsto (fun ε : ℝ => ((ε : ℂ) + Complex.I) * (x : ℂ))
      (𝓝 0) (𝓝 (Complex.I * (x : ℂ))) := by
    simpa only [Complex.ofReal_zero, zero_add] using
      ((Complex.continuous_ofReal.add_const Complex.I).mul_const (x : ℂ)).continuousAt.tendsto (x := 0)
  exact hk.comp ha

theorem nativeKContinuation_tendsto_negative_boundary (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => nativeKContinuation ν (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝 (0 : ℝ)) (𝓝 (nativeKContinuation ν (-Complex.I * (x : ℂ)))) := by
  have hk := (analyticAt_nativeKContinuation_argument ν (imaginary_negative_half_mem_slitPlane hx)).continuousAt.tendsto
  have ha : Tendsto (fun ε : ℝ => ((ε : ℂ) - Complex.I) * (x : ℂ))
      (𝓝 0) (𝓝 (-Complex.I * (x : ℂ))) := by
    simpa only [Pi.sub_apply, Complex.ofReal_zero, zero_sub] using
      ((Complex.continuous_ofReal.sub (continuous_const : Continuous (fun _ : ℝ => Complex.I))).mul_const
        (x : ℂ)).continuousAt.tendsto (x := 0)
  exact hk.comp ha

/-- The two genuine native-K limits reconstruct the actual same-sign DI kernel. -/
theorem nativeKContinuation_boundary_sum_tendsto {t : ℂ} (ht : t ≠ 0)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ =>
      nativeKContinuation (2 * Complex.I * t) (((ε : ℂ) + Complex.I) * (x : ℂ)) +
        nativeKContinuation (2 * Complex.I * t) (((ε : ℂ) - Complex.I) * (x : ℂ)))
      (𝓝 (0 : ℝ)) (𝓝 (-sameSignKernel t x)) := by
  have hh := (nativeKContinuation_tendsto_positive_boundary (2 * Complex.I * t) hx).add
    (nativeKContinuation_tendsto_negative_boundary (2 * Complex.I * t) hx)
  rw [nativeKContinuation_rotated_sum_sameSign ht hs hx] at hh
  exact hh

end

end Erdos287.KuznetsovRadial
