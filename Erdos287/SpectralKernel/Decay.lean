import Erdos287.SpectralKernel.DifferentialEquation

/-! Positivity and genuine exponential tails of the modified Bessel solutions. -/

namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem K_pos (r : ℝ) {x : ℝ} (hx : 0 < x) : 0 < K r x := by
  unfold K
  rw [integral_pos_iff_support_of_nonneg (fun v => integrand_nonneg r x v) (integrable_integrand r hx)]
  have hs : Function.support (integrand r x) = univ := by
    ext v
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne'
  rw [hs, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ici]
  exact ENNReal.zero_lt_top

theorem K_exponential_upper (r : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    K r x ≤ Real.exp (-x / 2) * K r (1 / 2) := by
  have hx0 : 0 < x := by linarith
  have hpoint (v : ℝ) : integrand r x v ≤ Real.exp (-x / 2) * integrand r (1 / 2) v := by
    have hc := Real.one_le_cosh v
    have hm := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hc)
    have ha : -x * Real.cosh v ≤ -x / 2 + -(1 / 2) * Real.cosh v := by nlinarith
    calc
      _ ≤ (Real.exp (-x / 2) * Real.exp (-(1 / 2) * Real.cosh v)) * Real.cosh (r * v) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (Real.cosh_pos _).le
      _ = _ := by unfold integrand; ring
  have hi := integral_mono (integrable_integrand r hx0)
    ((integrable_integrand r (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (-x / 2))) hpoint
  simpa only [integral_const_mul, K] using hi

theorem firstDerivative_le_neg_K {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    firstDerivative r x ≤ -K r x := by
  have hpoint (v : ℝ) : firstIntegrand r x v ≤ -integrand r x v := by
    have hh := mul_le_mul_of_nonneg_right (Real.one_le_cosh v) (integrand_nonneg r x v)
    dsimp [firstIntegrand]
    linarith
  have hh : (∫ v in Ici (0 : ℝ), firstIntegrand r x v) ≤ ∫ v in Ici (0 : ℝ), -integrand r x v := by
    convert! integral_mono (integrable_firstIntegrand hr hx) (integrable_integrand r hx).neg hpoint using 1
  simpa only [integral_neg, firstDerivative, K] using hh

theorem firstDerivative_neg {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) : firstDerivative r x < 0 :=
  (firstDerivative_le_neg_K hr hx).trans_lt (neg_neg_of_pos (K_pos r hx))

theorem abs_firstDerivative_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    |firstDerivative r x| ≤ K (r + 1) x := by
  calc
    _ ≤ ∫ v in Ici (0 : ℝ), |firstIntegrand r x v| := by
      simpa only [Real.norm_eq_abs, firstDerivative] using norm_integral_le_integral_norm
        (f := firstIntegrand r x) (μ := volume.restrict (Ici (0 : ℝ)))
    _ ≤ K (r + 1) x := by
      apply integral_mono_ae (integrable_firstIntegrand hr hx).abs (integrable_integrand (r + 1) hx)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
      exact firstIntegrand_majorant hr le_rfl hv

theorem firstDerivative_exponential_upper {r x : ℝ} (hr : 0 ≤ r) (hx : 1 ≤ x) :
    |firstDerivative r x| ≤ Real.exp (-x / 2) * K (r + 1) (1 / 2) :=
  (abs_firstDerivative_le hr (by linarith)).trans (K_exponential_upper (r + 1) hx)

theorem tendsto_K_atTop (r : ℝ) : Tendsto (K r) atTop (𝓝 0) := by
  have harg : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
    have ht : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_id
    convert! tendsto_neg_atTop_atBot.comp ht using 1 <;> (funext x; dsimp; ring)
  have hlim : Tendsto (fun x : ℝ => Real.exp (-x / 2) * K r (1 / 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using (Real.tendsto_exp_atBot.comp harg).mul_const (K r (1 / 2))
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (K_pos r (by linarith)).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact K_exponential_upper r hx

end

end Erdos287.SpectralKernel
