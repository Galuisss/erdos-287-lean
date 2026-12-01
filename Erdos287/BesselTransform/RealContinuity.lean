import Erdos287.BesselTransform.Removable
import Erdos287.BesselTransform.SmallFrequency

/-! Continuity of the actual same-sign DI transform along the real spectral parameter. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter BesselSeries
open scoped Topology

lemma norm_besselJ_small_imag {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : z.re = 0) : ‖Complex.besselJ z x‖ ≤ 2 * ‖Complex.Gamma (z + 1)‖⁻¹ := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hR : ‖1 + R x z‖ ≤ 2 := by
    have hh := (norm_add_le (1 : ℂ) (R x z)).trans
      (add_le_add le_rfl (norm_R_le hx.le hx' (by rw [hz]; norm_num)))
    norm_num only [norm_one] at hh
    have hs := small_argument_sq hx.le hx'
    linarith
  rw [besselJ_eq_orderJ (by rw [hz]; norm_num), orderJ, norm_mul, norm_mul, hp, one_mul, norm_inv]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr (norm_nonneg _))

lemma continuous_besselIntegral_imag {Y : ℝ} (g : LogTest Y) (z : ℝ → ℂ)
    (hz : Continuous z) (hzre : ∀ t, (z t).re = 0) : Continuous (fun t => besselIntegral g (z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hΓnative : ContinuousAt Complex.Gamma (z t₀ + 1) :=
    (Complex.hasDerivAt_Gamma_of_re_pos (s := z t₀ + 1) (by simp [hzre])).continuousAt
  have hΓ : ContinuousAt (fun t => Complex.Gamma (z t + 1)) t₀ :=
    ContinuousAt.comp (f := fun t : ℝ => z t + 1) (x := t₀) hΓnative (hz.continuousAt.add_const 1)
  have hΓ0 : Complex.Gamma (z t₀ + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hzre])
  have hi := hΓ.norm.inv₀ (norm_ne_zero_iff.mpr hΓ0)
  have hb : ∀ᶠ t in 𝓝 t₀, ‖Complex.Gamma (z t + 1)‖⁻¹ < ‖Complex.Gamma (z t₀ + 1)‖⁻¹ + 1 :=
    hi.eventually (gt_mem_nhds (lt_add_one _))
  unfold besselIntegral
  apply continuousAt_of_dominated
    (bound := fun u => (2 * (‖Complex.Gamma (z t₀ + 1)‖⁻¹ + 1)) * ‖g.profile u‖)
  · exact Eventually.of_forall (fun t => (besselIntegral_integrable g (z t)).aestronglyMeasurable)
  · filter_upwards [hb] with t ht
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_besselJ_small_imag (Real.exp_pos u) (g.window u hu).2.2 (hzre t)).trans
        (mul_le_mul_of_nonneg_left ht.le (by norm_num))
  · exact g.integrable.norm.const_mul _
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuousAt_const
    · exact ((hasDerivAt_native_besselJ_order (Real.exp_pos u) (g.window u hu).2.2
        (hzre t₀)).continuousAt.comp (f := z) (x := t₀) hz.continuousAt).mul continuousAt_const

theorem continuous_sameSignTransform_real {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (fun t : ℝ => sameSignTransform g.physical (t : ℂ)) := by
  have hcpos := continuous_besselIntegral_imag g (fun t => 2 * Complex.I * (t : ℂ))
    (by fun_prop) (by intro t; simp [Complex.mul_re])
  have hcneg := continuous_besselIntegral_imag g (fun t => -2 * Complex.I * (t : ℂ))
    (by fun_prop) (by intro t; simp [Complex.mul_re])
  apply continuous_iff_continuousAt.mpr
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst t₀
    rw [continuousAt_iff_punctured_nhds]
    have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    let C := Real.exp 200 * (1 + Real.log (2 * Y))
    have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (by linarith)
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (show ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 from
        (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by norm_num)))] with t ht
      exact ht.le
    have hm : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable
        (fun u => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have he : (fun u => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u) =
          (fun u => diCoefficient t * (Complex.besselJ (2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u -
            Complex.besselJ (-2 * Complex.I * (t : ℂ)) (Real.exp u) * g.profile u)) := by
        funext u
        rw [sameSignKernel_eq_diCoefficient t _ ht0]
        ring
      rw [he]
      exact (((besselIntegral_integrable g _).sub (besselIntegral_integrable g _)).const_mul _).aestronglyMeasurable
    have hd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ u : ℝ, ‖sameSignKernel (t : ℂ) (Real.exp u) * g.profile u‖ ≤ C * ‖g.profile u‖ := by
      filter_upwards [hnear] with t ht
      apply Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero, norm_zero, le_refl]
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hw := g.window u hu
        have hh := norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1 ht
        exact hh.trans (div_le_self hC (one_le_pow₀ (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)))
    have hl : ∀ᵐ u : ℝ, Tendsto (fun t : ℝ => sameSignKernel (t : ℂ) (Real.exp u) * g.profile u)
        (𝓝[≠] 0) (𝓝 (sameSignKernel 0 (Real.exp u) * g.profile u)) := by
      apply Eventually.of_forall
      intro u
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero]
        exact tendsto_const_nhds
      · have hh := (continuousAt_sameSignKernel_zero (Real.exp_pos u) (g.window u hu).2.2).comp (f := fun t : ℝ => (t : ℂ)) (x := 0)
          (Complex.continuous_ofReal.continuousAt : ContinuousAt (fun t : ℝ => (t : ℂ)) 0)
        exact (hh.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have hh := tendsto_integral_filter_of_dominated_convergence (fun u => C * ‖g.profile u‖)
      hm hd (g.integrable.norm.const_mul C) hl
    simpa only [← sameSignTransform_eq_logIntegral, Complex.ofReal_zero] using hh
  · have hs0 : Complex.sinh ((Real.pi : ℂ) * (t₀ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht₀))
    have hc : ContinuousAt diCoefficient t₀ := by
      unfold diCoefficient
      have hd : Continuous (fun t : ℝ => (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ))) := by fun_prop
      exact ContinuousAt.div (f := fun _ : ℝ => (Real.pi : ℂ))
        (g := fun t : ℝ => (2 : ℂ) * Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ)))
        continuousAt_const hd.continuousAt
        (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) hs0)
    apply (hc.mul (hcpos.continuousAt.sub hcneg.continuousAt)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht₀] with t ht
    exact sameSignTransform_eq_besselIntegral g t ht

end
end Erdos287.BesselTransform
