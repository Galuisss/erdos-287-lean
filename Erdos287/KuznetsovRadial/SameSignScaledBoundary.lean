import Erdos287.KuznetsovRadial.SameSignScaledAbel

/-! Actual native DI transforms of dilated compact tests and their genuine two-K Abel boundary. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma sameSignTransform_eq_physicalKernel (f : ℝ → ℂ) (t : ℂ) :
    sameSignTransform f t = ∫ x : ℝ in Ioi 0, sameSignKernel t x * (f x / (x : ℂ)) := by
  by_cases ht : t = 0
  · simp only [sameSignTransform, sameSignKernel, ht, ite_true]
  · simp only [sameSignTransform, sameSignKernel, ht, ite_false]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp only; ring)

theorem sameSignTransform_dilated_logIntegral {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) (t : ℂ) :
    sameSignTransform (dilatedPhysical g a) t =
      ∫ u : ℝ, sameSignKernel t (a * Real.exp u) * g.profile u := by
  rw [sameSignTransform_eq_physicalKernel]
  have hh := integral_comp_mul_left_Ioi' (fun x : ℝ => sameSignKernel t x *
    (dilatedPhysical g a x / (x : ℂ))) 0 ha
  rw [mul_zero] at hh
  rw [← hh, ← integral_smul]
  trans ∫ y : ℝ in Ioi 0, sameSignKernel t (a * y) * (g.physical y / (y : ℂ))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [dilatedPhysical]
    rw [mul_div_cancel_left₀ y ha.ne', Complex.real_smul, Complex.ofReal_mul]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  · rw [← integral_comp_exp]
    apply integral_congr_ae
    exact Eventually.of_forall (fun u => by
      dsimp only
      rw [LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Complex.real_smul]
      have hu : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
      field_simp)

def dilatedKBoundaryKernel (ν : ℂ) (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  nativeKBoundaryKernel ν (p.1, p.2 + Real.log a)

lemma continuous_dilatedKBoundaryKernel (ν : ℂ) (a : ℝ) : Continuous (dilatedKBoundaryKernel ν a) :=
  (continuous_nativeKBoundaryKernel ν).comp (by fun_prop)

def nativeDilatedKAbelAverage {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, dilatedKBoundaryKernel ν a (ε, u) * g.profile u

lemma integrable_nativeDilatedKAbelAverage {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) :
    Integrable (fun u : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) := by
  have hc : Continuous (fun u : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) :=
    ((continuous_dilatedKBoundaryKernel ν a).comp (continuous_const.prodMk continuous_id)).mul g.smooth.continuous
  exact hc.integrable_of_hasCompactSupport g.compact.mul_left

theorem continuousAt_nativeDilatedKAbelAverage_zero {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) :
    ContinuousAt (nativeDilatedKAbelAverage g a ν) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod g.compact).exists_bound_of_continuousOn
    (continuous_dilatedKBoundaryKernel ν a).continuousOn
  unfold nativeDilatedKAbelAverage
  apply continuousAt_of_dominated (bound := fun u : ℝ => C * ‖g.profile u‖)
  · exact Eventually.of_forall (fun ε => (integrable_nativeDilatedKAbelAverage g a ν ε).aestronglyMeasurable)
  · filter_upwards [show ∀ᶠ ε : ℝ in 𝓝 0, ε ∈ Icc (-1 : ℝ) 1 from Icc_mem_nhds (by norm_num) (by norm_num)] with ε hε
    exact Eventually.of_forall (fun u => by
      by_cases hu : g.profile u = 0
      · simp only [hu, mul_zero, norm_zero, le_refl]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC (ε, u) ⟨hε, subset_tsupport _ hu⟩) (norm_nonneg _))
  · exact g.integrable.norm.const_mul C
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun ε : ℝ => dilatedKBoundaryKernel ν a (ε, u) * g.profile u) :=
        ((continuous_dilatedKBoundaryKernel ν a).comp (continuous_id.prodMk continuous_const)).mul continuous_const
      exact hc.continuousAt)

lemma nativeDilatedKAbelAverage_zero {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    nativeDilatedKAbelAverage g a (2 * Complex.I * t) 0 = -sameSignTransform (dilatedPhysical g a) t := by
  rw [nativeDilatedKAbelAverage, sameSignTransform_dilated_logIntegral g ha, ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKBoundaryKernel, nativeKBoundaryKernel]
    simp only [Complex.ofReal_zero, zero_add, zero_sub]
    rw [nativeKContinuation_rotated_sum_sameSign ht hs (Real.exp_pos (u + Real.log a)),
      Real.exp_add, Real.exp_log ha, mul_comm (Real.exp u) a]
    ring)

def complexDilatedKAbelAverage {Y : ℝ} (g : LogTest Y) (a : ℝ) (ν : ℂ) (ε : ℝ) : ℂ :=
  ∫ u : ℝ, (complexKIntegral ν (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)) +
    complexKIntegral ν (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ))) * g.profile u

theorem complexDilatedKAbelAverage_eq_native {Y : ℝ} (g : LogTest Y) (a : ℝ) {ν : ℂ}
    (hν : ν ∈ BesselConnection.orderStrip) (hs : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    complexDilatedKAbelAverage g a ν ε = nativeDilatedKAbelAverage g a ν ε := by
  unfold complexDilatedKAbelAverage nativeDilatedKAbelAverage
  apply integral_congr_ae
  exact Eventually.of_forall (fun u => by
    dsimp only [dilatedKBoundaryKernel, nativeKBoundaryKernel]
    have hp : 0 < (((ε : ℂ) + Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.ofReal_im, Complex.add_im, Complex.I_im, zero_add, mul_zero, sub_zero] using
        mul_pos hε (Real.exp_pos _)
    have hm : 0 < (((ε : ℂ) - Complex.I) * (Real.exp (u + Real.log a) : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
        Complex.ofReal_im, Complex.sub_im, Complex.I_im, zero_sub, mul_zero, sub_zero] using
        mul_pos hε (Real.exp_pos _)
    rw [complexKIntegral_eq_nativeKContinuation hν hs hp, complexKIntegral_eq_nativeKContinuation hν hs hm])

/-- The actual dilated native J test has its genuine absolutely convergent K Abel boundary. -/
theorem complexDilatedKAbelAverage_tendsto {Y : ℝ} (g : LogTest Y) {a : ℝ} (ha : 0 < a) {t : ℂ}
    (ht : t ≠ 0) (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    Tendsto (complexDilatedKAbelAverage g a (2 * Complex.I * t)) (𝓝[>] (0 : ℝ))
      (𝓝 (-sameSignTransform (dilatedPhysical g a) t)) := by
  have hh := (continuousAt_nativeDilatedKAbelAverage_zero g a (2 * Complex.I * t)).tendsto
  rw [nativeDilatedKAbelAverage_zero g ha ht hs] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (complexDilatedKAbelAverage_eq_native g a hν hs hε).symm

end

end Erdos287.KuznetsovRadial
