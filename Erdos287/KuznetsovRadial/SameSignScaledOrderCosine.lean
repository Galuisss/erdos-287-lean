import Erdos287.KuznetsovRadial.SameSignScaledKSource

/-! The actual dilated native J transform is the genuine imaginary-order cosine transform. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma continuous_physicalDampedCosine_scaled_cosh {Y : ℝ} (g : LogTest Y) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 ≤ ε) :
    Continuous (fun v : ℝ => physicalDampedCosine g ε (a * Real.cosh v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  simp_rw [physicalDampedCosine_logIntegral]
  apply continuousAt_of_dominated (bound := fun u : ℝ => ‖g.profile u‖)
  · exact Eventually.of_forall (fun w => by
      have hg := g.smooth.continuous
      exact (by fun_prop : Continuous (fun u : ℝ =>
        ((Real.exp (-ε * (a * Real.cosh w * Real.exp u)) : ℂ) *
          Complex.cos ((a * Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w => Eventually.of_forall
      (norm_dampedCosine_log_integrand_le g hε (mul_pos ha (Real.cosh_pos w)).le))
  · exact g.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun w : ℝ => ((Real.exp (-ε * (a * Real.cosh w * Real.exp u)) : ℂ) *
        Complex.cos ((a * Real.cosh w * Real.exp u : ℝ) : ℂ)) * g.profile u) := by fun_prop
      exact hc.continuousAt)

lemma norm_scaledOrderCosine_integrand_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) {a : ℝ}
    (ha : 1 ≤ a) {ν : ℂ} (hν : |ν.re| ≤ 1) {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 ≤ v) :
    ‖Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v)‖ ≤
      (4 * physicalDensitySecondBudget g) * Real.exp (-v) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hB : 0 ≤ physicalDensitySecondBudget g := integral_nonneg (fun _ => norm_nonneg _)
  have hden : Real.cosh v ^ 2 ≤ (a * Real.cosh v) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos v).le (le_mul_of_one_le_left (Real.cosh_pos v).le ha) 2
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalDampedCosine_le g hY hε (mul_pos ha0 (Real.cosh_pos v)))
    (norm_nonneg _)).trans
  calc
    _ ≤ ‖Complex.cosh (ν * (v : ℂ))‖ * (physicalDensitySecondBudget g / Real.cosh v ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (sq_pos_of_pos (Real.cosh_pos _)) hden) (norm_nonneg _)
    _ = physicalDensitySecondBudget g * (‖Complex.cosh (ν * (v : ℂ))‖ / Real.cosh v ^ 2) := by ring
    _ ≤ physicalDensitySecondBudget g * (4 * Real.exp (-v)) :=
      mul_le_mul_of_nonneg_left (cosh_order_quadratic_majorant hν hv) hB
    _ = _ := by ring

theorem scaledOrderCosine_integral_tendsto_zero {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Tendsto (fun ε : ℝ => ∫ v : ℝ in Ici 0,
      Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g ε (a * Real.cosh v)) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ in Ici 0, Complex.cosh (ν * (v : ℂ)) * physicalDampedCosine g 0 (a * Real.cosh v))) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hi : IntegrableOn (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) (Ici 0) := by
    have he : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    exact he.const_mul _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => (4 * physicalDensitySecondBudget g) * Real.exp (-v)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((by fun_prop : Continuous (fun v : ℝ => Complex.cosh (ν * (v : ℂ)))).mul
      (continuous_physicalDampedCosine_scaled_cosh g ha0 hε.le)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    exact norm_scaledOrderCosine_integrand_le g hY ha hν hε.le hv
  · exact Eventually.of_forall (fun v =>
      (physicalDampedCosine_tendsto_zero g (mul_pos ha0 (Real.cosh_pos v)).le).const_mul _)

/-- The true dilated compact test retains its actual native J order-cosine representation. -/
theorem sameSignTransform_dilated_eq_orderCosine {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    {a : ℝ} (ha : 1 ≤ a) {t : ℂ} (ht : t ≠ 0)
    (hν : 2 * Complex.I * t ∈ BesselConnection.orderStrip)
    (hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * t)) ≠ 0) :
    sameSignTransform (dilatedPhysical g a) t = -2 * ∫ v : ℝ in Ici 0,
      Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalCosineSource g (a * Real.cosh v) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hν' : |(2 * Complex.I * t).re| ≤ 1 := by
    change -(1 / 2 : ℝ) < (2 * Complex.I * t).re ∧ (2 * Complex.I * t).re < 1 / 2 at hν
    exact abs_le.mpr ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hlim := (scaledOrderCosine_integral_tendsto_zero g hY ha hν').const_mul (2 : ℂ)
  have hlim' : Tendsto (complexDilatedKAbelAverage g a (2 * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (2 * ∫ v : ℝ in Ici 0,
        Complex.cosh ((2 * Complex.I * t) * (v : ℂ)) * physicalDampedCosine g 0 (a * Real.cosh v))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (complexDilatedKAbelAverage_eq_orderCosine g hY ha0 (2 * Complex.I * t) hε).symm
  have hh := tendsto_nhds_unique (complexDilatedKAbelAverage_tendsto g ha0 ht hν hs) hlim'
  simp only [physicalDampedCosine_zero] at hh
  linear_combination -hh

end

end Erdos287.KuznetsovRadial
