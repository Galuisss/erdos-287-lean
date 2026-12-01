import Erdos287.KuznetsovRadial.SameSignDampedCosine

/-! Uniform removal of physical damping in the actual order-cosine transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma norm_dampedCosine_log_integrand_le {Y : ℝ} (g : LogTest Y) {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (u : ℝ) :
    ‖((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u‖ ≤
      ‖g.profile u‖ := by
  have he : Real.exp (-ε * (q * Real.exp u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (by positivity))
  have hc : ‖Complex.cos ((q * Real.exp u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hh := mul_le_mul he hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg (g.profile u))

lemma physicalDampedCosine_tendsto_zero {Y : ℝ} (g : LogTest Y) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun ε : ℝ => physicalDampedCosine g ε q) (𝓝[>] (0 : ℝ))
      (𝓝 (physicalDampedCosine g 0 q)) := by
  have hm : ∀ ε : ℝ, AEStronglyMeasurable (fun u : ℝ =>
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u) := by
    intro ε
    apply Continuous.aestronglyMeasurable
    have hg := g.smooth.continuous
    fun_prop
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ u : ℝ,
      ‖((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u‖ ≤ ‖g.profile u‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Eventually.of_forall (norm_dampedCosine_log_integrand_le g hε.le hq)
  have hl : ∀ᵐ u : ℝ, Tendsto (fun ε : ℝ =>
      ((Real.exp (-ε * (q * Real.exp u)) : ℂ) * Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u)
      (𝓝[>] 0) (𝓝 (((Real.exp (-(0 : ℝ) * (q * Real.exp u)) : ℂ) *
        Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u)) := by
    apply Eventually.of_forall
    intro u
    have hc : Continuous (fun ε : ℝ => ((Real.exp (-ε * (q * Real.exp u)) : ℂ) *
      Complex.cos ((q * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [physicalDampedCosine_logIntegral] using
    tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => ‖g.profile u‖)
      (Eventually.of_forall hm) hb g.integrable.norm hl

lemma continuous_physicalDampedCosine_cosh {Y : ℝ} (g : LogTest Y) {ε : ℝ} (hε : 0 ≤ ε) :
    Continuous (fun v : ℝ => physicalDampedCosine g ε (Real.cosh v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  simp_rw [physicalDampedCosine_logIntegral]
  apply continuousAt_of_dominated (bound := fun u : ℝ => ‖g.profile u‖)
  · apply Eventually.of_forall
    intro w
    apply Continuous.aestronglyMeasurable
    have hg := g.smooth.continuous
    fun_prop
  · exact Eventually.of_forall (fun w => Eventually.of_forall
      (norm_dampedCosine_log_integrand_le g hε (Real.cosh_pos w).le))
  · exact g.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun w : ℝ => ((Real.exp (-ε * (Real.cosh w * Real.exp u)) : ℂ) *
        Complex.cos ((Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
      exact hc.continuousAt)

lemma cosh_order_quadratic_majorant {ν : ℂ} (hν : |ν.re| ≤ 1) {v : ℝ} (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ))‖ / (Real.cosh v) ^ 2 ≤ 4 * Real.exp (-v) := by
  have hn : ‖Complex.cosh (ν * (v : ℂ))‖ ≤ Real.exp v := by
    have hh := norm_cosh_le_real_cosh (ν * (v : ℂ))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hh
    calc
      _ ≤ Real.cosh (ν.re * v) := hh
      _ = Real.cosh (|ν.re| * v) := by
        rw [← Real.cosh_abs (ν.re * v), abs_mul, abs_of_nonneg hv]
      _ ≤ Real.exp (|ν.re| * v) := SpectralKernel.cosh_le_exp_of_nonneg (by positivity)
      _ ≤ Real.exp v := Real.exp_le_exp.mpr (by nlinarith)
  have hc : Real.exp v ≤ 2 * Real.cosh v := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-v)]
  have hs : (Real.exp v) ^ 2 ≤ 4 * (Real.cosh v) ^ 2 := by
    nlinarith [Real.cosh_pos v, Real.exp_pos v]
  calc
    _ ≤ Real.exp v / (Real.cosh v) ^ 2 := div_le_div_of_nonneg_right hn (sq_nonneg _)
    _ ≤ 4 / Real.exp v := (div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos _)) (Real.exp_pos _)).mpr (by nlinarith)
    _ = _ := by rw [Real.exp_neg]; ring

lemma norm_orderCosine_integrand_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {ν : ℂ}
    (hν : |ν.re| ≤ 1) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v)‖ ≤
      (4 * physicalDensitySecondBudget g) * Real.exp (-v) := by
  have hB : 0 ≤ physicalDensitySecondBudget g := integral_nonneg (fun _ => norm_nonneg _)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalDampedCosine_le g hY hε (Real.cosh_pos v)) (norm_nonneg _)).trans
  calc
    _ = physicalDensitySecondBudget g * (‖Complex.cosh (ν * (v : ℂ))‖ / (Real.cosh v) ^ 2) := by ring
    _ ≤ physicalDensitySecondBudget g * (4 * Real.exp (-v)) :=
      mul_le_mul_of_nonneg_left (cosh_order_quadratic_majorant hν hv) hB
    _ = _ := by ring

/-- Source integration by parts permits removal of Abel damping under the actual order integral. -/
theorem orderCosine_integral_tendsto_zero {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {ν : ℂ}
    (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (Real.cosh v)) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ici 0, Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g 0 (Real.cosh v))) := by
  have hi : IntegrableOn (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) (Ici 0) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact he.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((by fun_prop : Continuous (fun v : ℝ => Complex.cosh (ν * (v : ℂ)))).mul
      (continuous_physicalDampedCosine_cosh g hε.le)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact norm_orderCosine_integrand_le g hY hν hε.le hv
  · exact Eventually.of_forall (fun v => (physicalDampedCosine_tendsto_zero g (Real.cosh_pos v).le).const_mul _)

end

end Erdos287.KuznetsovRadial
