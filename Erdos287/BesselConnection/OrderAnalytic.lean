import Erdos287.BesselConnection.Schlafli
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic

/-! Entire dependence of the genuine K integral on its complex order. -/

namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

/-- The actual derivative of the K integrand in its order. -/
def orderIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.sinh (ν * (v : ℂ)) * (v : ℂ)

lemma norm_sinh_le_real_cosh (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [Complex.norm_exp, Complex.neg_re] using norm_sub_le (Complex.exp z) (Complex.exp (-z))

lemma hasDerivAt_kIntegrand_order (ν : ℂ) (x v : ℝ) :
    HasDerivAt (fun ν => kIntegrand ν x v) (orderIntegrand ν x v) ν := by
  have hd := ((Complex.hasDerivAt_cosh (ν * (v : ℂ))).comp ν
    ((hasDerivAt_id ν).mul_const (v : ℂ))).const_mul
    (Real.exp (-x * Real.cosh v) : ℂ)
  convert! hd using 1
  simp only [one_mul, orderIntegrand]
  ring

lemma orderIntegrand_ball_bound {ν₀ ν : ℂ} (hν : ν ∈ Metric.closedBall ν₀ 1)
    (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖orderIntegrand ν x v‖ ≤ 2 * SpectralKernel.integrand (|ν₀.re| + 2) x v := by
  have hr : |ν.re| ≤ |ν₀.re| + 1 := by
    have hd : ‖ν - ν₀‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hν
    have hr' := (Complex.abs_re_le_norm (ν - ν₀)).trans hd
    simp only [Complex.sub_re] at hr'
    calc
      |ν.re| = |ν.re - ν₀.re + ν₀.re| := by congr 1; ring
      _ ≤ |ν.re - ν₀.re| + |ν₀.re| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcosh : Real.cosh (ν.re * v) ≤ Real.exp ((|ν₀.re| + 1) * v) := by
    calc
      _ = Real.cosh (|ν.re| * v) := by rw [← Real.cosh_abs (ν.re * v), abs_mul, abs_of_nonneg hv]
      _ ≤ Real.exp (|ν.re| * v) :=
        SpectralKernel.cosh_le_exp_of_nonneg (mul_nonneg (abs_nonneg _) hv)
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hv)
  have hmajor : Real.cosh (ν.re * v) * v ≤ 2 * Real.cosh ((|ν₀.re| + 2) * v) := by
    calc
      _ ≤ Real.exp ((|ν₀.re| + 1) * v) * Real.exp v := by
        apply mul_le_mul hcosh (by linarith [Real.add_one_le_exp v]) hv (Real.exp_pos _).le
      _ = Real.exp ((|ν₀.re| + 2) * v) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-((|ν₀.re| + 2) * v))]
  rw [orderIntegrand, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  have hs := norm_sinh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hs
  have h1 := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-x * Real.cosh v)).le
  have h2 := mul_le_mul_of_nonneg_right h1 hv
  have h3 := mul_le_mul_of_nonneg_left hmajor (Real.exp_pos (-x * Real.cosh v)).le
  dsimp only [SpectralKernel.integrand]
  nlinarith only [h2, h3]

/-- Differentiation in the complex order is justified by an actual integrable majorant. -/
theorem hasDerivAt_K_order (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => K z x) (∫ v in Ici (0 : ℝ), orderIntegrand ν x v) ν := by
  have hn : Metric.closedBall ν 1 ∈ 𝓝 ν := Metric.closedBall_mem_nhds _ (by norm_num)
  have hm : AEStronglyMeasurable (orderIntegrand ν x) (volume.restrict (Ici 0)) := by
    apply Continuous.aestronglyMeasurable
    unfold orderIntegrand
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ)))
    (F := fun z v => kIntegrand z x v) (F' := fun z v => orderIntegrand z x v)
    (bound := fun v => 2 * SpectralKernel.integrand (|ν.re| + 2) x v) hn
    (Eventually.of_forall (fun z => (continuous_kIntegrand z x).aestronglyMeasurable))
    (integrable_kIntegrand ν hx) hm ?_
    ((SpectralKernel.integrable_integrand (|ν.re| + 2) hx).const_mul 2)
    (Eventually.of_forall (fun v z _ => hasDerivAt_kIntegrand_order z x v))
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact fun z hz => orderIntegrand_ball_bound hz x hv

/-- The genuine K function is entire in its order, at each fixed positive argument. -/
theorem differentiable_K_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun ν => K ν x) :=
  fun ν => (hasDerivAt_K_order ν hx).differentiableAt

theorem analyticOnNhd_K_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun ν => K ν x) univ :=
  (differentiable_K_order hx).differentiableOn.analyticOnNhd isOpen_univ

end
end Erdos287.BesselConnection
