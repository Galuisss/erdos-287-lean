import Erdos287.BesselTransform.RealContinuity

/-! Continuity through zero of the actual DI transform on the exceptional parameter interval. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set Filter BesselSeries BesselOrder
open scoped Topology

lemma hasDerivAt_native_besselJ_order_strip {x : ℝ} {z : ℂ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hz : -(1 / 4 : ℝ) < z.re) :
    HasDerivAt (fun w : ℂ => Complex.besselJ w x) (orderJDeriv x z) z := by
  have hbase : (x : ℂ) / 2 ≠ 0 := div_ne_zero (by exact_mod_cast hx.ne') (by norm_num)
  have hp := (Complex.hasStrictDerivAt_const_cpow (x := (x : ℂ) / 2) (y := z) (Or.inl hbase)).hasDerivAt
  have hre : 0 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hΓ := (Complex.hasDerivAt_Gamma_of_re_pos hre).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const 1)
  have hΓ0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hR := (hasDerivAt_R hx.le hx' hz.le).differentiableAt.hasDerivAt
  have hd : HasDerivAt (orderJ x) (orderJDeriv x z) z := by
    convert! ((hp.mul (hΓ.inv hΓ0)).mul (hR.const_add 1)) using 1
    simp only [orderJDeriv, gammaInverseDeriv, mul_one, Function.comp_apply, id_eq, Pi.mul_apply, Pi.inv_apply]
    ring
  apply hd.congr_of_eventuallyEq
  have hs : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hs.mem_nhds hz] with w hw
  exact besselJ_eq_orderJ hw.le

lemma integrable_sameSignKernel_nonzero {Y : ℝ} (g : LogTest Y) {t : ℂ} (ht : t ≠ 0) :
    Integrable (fun u : ℝ => sameSignKernel t (Real.exp u) * g.profile u) := by
  have he : (fun u : ℝ => sameSignKernel t (Real.exp u) * g.profile u) =
      (fun u => ((Real.pi : ℂ) / Complex.sinh ((Real.pi : ℂ) * t) / (2 * Complex.I)) *
        (Complex.besselJ (2 * Complex.I * t) (Real.exp u) * g.profile u -
          Complex.besselJ (-2 * Complex.I * t) (Real.exp u) * g.profile u)) := by
    funext u
    rw [sameSignKernel, ite_eq_right ht]
    ring
  rw [he]
  exact ((besselIntegral_integrable g _).sub (besselIntegral_integrable g _)).const_mul _

lemma aestronglyMeasurable_sameSignKernel_zero {Y : ℝ} (g : LogTest Y) :
    AEStronglyMeasurable (fun u : ℝ => sameSignKernel 0 (Real.exp u) * g.profile u) := by
  let F : ℝ → ℝ → ℂ := fun t u => if t = 0 then 0 else sameSignKernel (t : ℂ) (Real.exp u) * g.profile u
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) (f := F)
  · intro t
    by_cases ht : t = 0
    · simpa only [F, ht, ite_true] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)))
    · simpa only [F, ite_eq_right ht] using (integrable_sameSignKernel_nonzero g (Complex.ofReal_ne_zero.mpr ht)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [F, hu, mul_zero, ite_self]
      exact tendsto_const_nhds
    · have hc := (continuousAt_sameSignKernel_zero (Real.exp_pos u) (g.window u hu).2.2).comp
        (f := fun t : ℝ => (t : ℂ)) (x := 0) Complex.continuous_ofReal.continuousAt
      apply ((hc.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [F, ite_eq_right (show t ≠ 0 from ht), Function.comp_apply, Pi.mul_apply]

lemma continuousAt_sameSignKernel_strip {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) {t : ℂ}
    (ht : t ≠ 0) (hp : -(1 / 4 : ℝ) < (2 * Complex.I * t).re)
    (hm : -(1 / 4 : ℝ) < (-2 * Complex.I * t).re)
    (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) : ContinuousAt (fun w => sameSignKernel w x) t := by
  have hpos := (hasDerivAt_native_besselJ_order_strip hx hx' hp).continuousAt.comp
    (f := fun w : ℂ => 2 * Complex.I * w) (x := t) (by fun_prop)
  have hneg := (hasDerivAt_native_besselJ_order_strip hx hx' hm).continuousAt.comp
    (f := fun w : ℂ => -2 * Complex.I * w) (x := t) (by fun_prop)
  have hsin : Continuous (fun w : ℂ => Complex.sinh ((Real.pi : ℂ) * w)) := by fun_prop
  have hc := (continuousAt_const.div (f := fun _ : ℂ => (Real.pi : ℂ)) hsin.continuousAt hs).mul
    ((hpos.sub hneg).div_const (2 * Complex.I))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with w hw
  simp only [sameSignKernel, ite_eq_right hw, Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]

lemma continuous_sameSignKernel_exceptional {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Continuous (fun r : Icc (0 : ℝ) (7 / 64) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (7 / 64) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero hx hx'
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sin_exceptional_pos hrpos r.property.2).ne') Complex.I_ne_zero
    have hp : -(1 / 4 : ℝ) < (2 * Complex.I * ((r.val : ℂ) * Complex.I)).re := by
      norm_num [Complex.mul_re, Complex.mul_im]
      nlinarith [r.property.2]
    have hm : -(1 / 4 : ℝ) < (-2 * Complex.I * ((r.val : ℂ) * Complex.I)).re := by
      norm_num [Complex.mul_re, Complex.mul_im]
      nlinarith [r.property.1]
    exact (continuousAt_sameSignKernel_strip hx hx'
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hp hm hs).comp
        (f := fun s : Icc (0 : ℝ) (7 / 64) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

theorem continuous_sameSignTransform_exceptional {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (fun r : Icc (0 : ℝ) (7 / 64) => sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (7 / 32 : ℝ)
  have hbase : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) := by
    have hh := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    positivity
  apply continuous_of_dominated (bound := fun u => C * ‖g.profile u‖)
  · intro r
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using aestronglyMeasurable_sameSignKernel_zero g
    · exact (integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)).aestronglyMeasurable
  · intro r
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw := g.window u hu
      by_cases hr : r.val = 0
      · simp only [hr, Complex.ofReal_zero, zero_mul]
        have hh := norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1
          (t := 0) (by norm_num)
        norm_num only [abs_zero, add_zero, one_pow, div_one, Complex.ofReal_zero] at hh
        exact hh.trans (le_mul_of_one_le_right hbase (Real.one_le_rpow hY (by norm_num)))
      · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
        have hh := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hpos r.property.2
        exact hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY (by linarith [r.property.2])) hbase)
  · exact g.integrable.norm.const_mul C
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuous_const
    · exact (continuous_sameSignKernel_exceptional (Real.exp_pos u) (g.window u hu).2.2).mul continuous_const

end
end Erdos287.BesselTransform
