import Erdos287.KuznetsovRadial.SameSignCosineCutoff

/-! A genuine finite-interval Fourier approximate identity for the physical Watson cutoff. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def cosineIntervalAverage (f : ℝ → ℂ) (D s : ℝ) : ℂ :=
  (D : ℝ) • ∫ r : ℝ in 0..s, watsonCosineDensity (D * r) * f r

def cosineIntervalFunction (f : ℝ → ℂ) (D s z : ℝ) : ℂ :=
  (Ioc 0 (D * s)).indicator (fun r : ℝ => watsonCosineDensity r * f (r / D)) z

lemma cosineIntervalAverage_eq_integral {f : ℝ → ℂ} {D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s) :
    cosineIntervalAverage f D s = ∫ z : ℝ, cosineIntervalFunction f D s z := by
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (f := fun z : ℝ => watsonCosineDensity z * f (z / D)) (a := 0) (b := s) D
  simp only [mul_zero] at hh
  have he : (fun r : ℝ => watsonCosineDensity (D * r) * f (D * r / D)) =
      fun r : ℝ => watsonCosineDensity (D * r) * f r := by
    funext r
    rw [mul_div_cancel_left₀ r hD.ne']
  rw [he] at hh
  rw [cosineIntervalAverage, hh, intervalIntegral.integral_of_le (mul_nonneg hD.le hs),
    ← integral_indicator measurableSet_Ioc]
  rfl

lemma measurable_cosineIntervalFunction {f : ℝ → ℂ} (hf : Continuous f) (D s : ℝ) :
    Measurable (cosineIntervalFunction f D s) :=
  (((continuous_watsonCosineDensity).mul (hf.comp (continuous_id.div_const D))).measurable).indicator measurableSet_Ioc

lemma norm_cosineIntervalFunction_le {f : ℝ → ℂ} {C D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s)
    (hbound : ∀ r ∈ Icc 0 s, ‖f r‖ ≤ C) (z : ℝ) :
    ‖cosineIntervalFunction f D s z‖ ≤ C * ‖watsonCosineDensity z‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hs⟩)
  by_cases hz : z ∈ Ioc 0 (D * s)
  · have hr : z / D ∈ Icc 0 s :=
      ⟨div_nonneg hz.1.le hD.le, (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hz.2)⟩
    rw [cosineIntervalFunction, indicator_of_mem hz, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbound _ hr) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · simp only [cosineIntervalFunction, indicator_of_notMem hz, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

theorem integrable_cosineIntervalFunction {f : ℝ → ℂ} (hf : Continuous f) {C D s : ℝ}
    (hD : 0 < D) (hs : 0 ≤ s) (hbound : ∀ r ∈ Icc 0 s, ‖f r‖ ≤ C) :
    Integrable (cosineIntervalFunction f D s) :=
  (integrable_watsonCosineDensity.norm.const_mul C).mono'
    (measurable_cosineIntervalFunction hf D s).aestronglyMeasurable
    (Eventually.of_forall (norm_cosineIntervalFunction_le hD hs hbound))

theorem norm_cosineIntervalAverage_le {f : ℝ → ℂ} (hf : Continuous f) {C D s : ℝ}
    (hD : 0 < D) (hs : 0 ≤ s) (hbound : ∀ r ∈ Icc 0 s, ‖f r‖ ≤ C) :
    ‖cosineIntervalAverage f D s‖ ≤ C * ∫ z : ℝ, ‖watsonCosineDensity z‖ := by
  rw [cosineIntervalAverage_eq_integral hD hs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (integrable_watsonCosineDensity.norm.const_mul C)
  exact Eventually.of_forall (norm_cosineIntervalFunction_le hD hs hbound)

lemma cosineIntervalFunction_tendsto {f : ℝ → ℂ} (hf : Continuous f) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Tendsto (fun D : ℝ => cosineIntervalFunction f D s z) atTop
      (𝓝 ((Ioi 0).indicator (fun r : ℝ => watsonCosineDensity r * f 0) z)) := by
  by_cases hz : 0 < z
  · have harg : Tendsto (fun D : ℝ => z / D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hh := (hf.continuousAt.tendsto.comp harg).const_mul (watsonCosineDensity z)
    rw [indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz)]
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (z / s)] with D hD
    have hb : z ≤ D * s := (div_le_iff₀ hs).mp hD
    change watsonCosineDensity z * f (z / D) =
      (Ioc 0 (D * s)).indicator (fun r : ℝ => watsonCosineDensity r * f (r / D)) z
    rw [indicator_of_mem (show z ∈ Ioc 0 (D * s) from ⟨hz, hb⟩)]
  · have hn : ∀ D : ℝ, z ∉ Ioc 0 (D * s) := fun D hz' => hz hz'.1
    simp only [cosineIntervalFunction, indicator_of_notMem (show z ∉ Ioi 0 from hz)]
    simpa only [indicator_of_notMem (hn _)] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

/-- The actual cutoff Fourier density has its half-mass limit on each positive finite interval. -/
theorem cosineIntervalAverage_tendsto {f : ℝ → ℂ} (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun D : ℝ => cosineIntervalAverage f D s) atTop (𝓝 ((1 / 2 : ℂ) * f 0)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hi := integrable_watsonCosineDensity.norm.const_mul C
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ => C * ‖watsonCosineDensity z‖)
    (Eventually.of_forall (fun D => (measurable_cosineIntervalFunction hf D s).aestronglyMeasurable))
    (by filter_upwards [eventually_gt_atTop 0] with D hD
        exact Eventually.of_forall (norm_cosineIntervalFunction_le hD hs.le hC)) hi
    (Eventually.of_forall (cosineIntervalFunction_tendsto hf hs))
  rw [integral_indicator measurableSet_Ioi, integral_mul_const, integral_watsonCosineDensity_positive] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with D hD
  exact (cosineIntervalAverage_eq_integral hD hs.le).symm

end

end Erdos287.KuznetsovRadial
