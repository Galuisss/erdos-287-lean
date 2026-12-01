import Erdos287.KuznetsovRadial.SameSignPhysicalCutoff
import Erdos287.KuznetsovRadial.SameSignSonineBounds

/-! The actual compact inverse sources converge through the Volterra operator, with a
uniform linear bound at every bounded positive argument. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform HolomorphicPoincare DoubleHeight
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma norm_volterraBesselKernel_le {x X p : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X)
    (hp : p ∈ Icc 0 x) :
    ‖besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤ Real.exp (X ^ 2 / 4) := by
  apply (norm_besselSeries_le_exp 1 _).trans
  apply Real.exp_le_exp.mpr
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [hp.1, hp.2])]
  nlinarith [sq_nonneg p]

lemma norm_cutoffVolterraSource_bessel_le {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (R : ℝ) {x X p : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hp : p ∈ Icc 0 x) :
    ‖cutoffVolterraSource g hY R p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤
      x * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
        Real.exp (X ^ 2 / 4) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hs : ‖cutoffVolterraSource g hY R p‖ ≤ p * C := by
    simpa only [abs_of_nonneg hp.1] using
      (norm_cutoffVolterraSource_le g hY R p).trans
        (norm_sameSignVolterraSource_le_linear g hY p)
  rw [norm_mul]
  exact (mul_le_mul hs (norm_volterraBesselKernel_le hx hxX hp) (norm_nonneg _)
    (mul_nonneg hp.1 hC)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp.2 hC) (Real.exp_pos _).le)

/-- The cutoff inverse source has an actual Volterra majorant independent of its radius. -/
theorem norm_sameSignVolterraTransform_cutoffVolterraSource_le {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (R : ℝ) {x X : ℝ} (hx : 0 < x) (hxX : x ≤ X) :
    ‖sameSignVolterraTransform (cutoffVolterraSource g hY R) x‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) * x *
        (1 + X ^ 2 * Real.exp (X ^ 2 / 4)) := by
  let C := SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY)
  let E := Real.exp (X ^ 2 / 4)
  have hC : 0 ≤ C := apply_nonneg _ _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hs : ‖cutoffVolterraSource g hY R x‖ ≤ x * C := by
    simpa only [abs_of_pos hx] using
      (norm_cutoffVolterraSource_le g hY R x).trans
        (norm_sameSignVolterraSource_le_linear g hY x)
  have hi : ‖∫ p in (0 : ℝ)..x, cutoffVolterraSource g hY R p *
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ ≤ (x * C * E) * x := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := x) (C := x * C * E) (fun p hp =>
        norm_cutoffVolterraSource_bessel_le g hY R hx.le hxX
          (by rw [uIoc_of_le hx.le] at hp; exact ⟨hp.1.le, hp.2⟩))
    simpa only [sub_zero, abs_of_pos hx] using hb
  have hsq : x ^ 2 ≤ X ^ 2 := by nlinarith [hx.le.trans hxX]
  unfold sameSignVolterraTransform
  calc
    _ ≤ ‖cutoffVolterraSource g hY R x‖ +
        ‖(x / 2 : ℝ) • ∫ p in (0 : ℝ)..x, cutoffVolterraSource g hY R p *
          besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ x * C + (x / 2) * ((x * C * E) * x) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact add_le_add hs (mul_le_mul_of_nonneg_left hi (by positivity))
    _ ≤ x * C + x * ((x * C * E) * x) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith : x / 2 ≤ x)
        (mul_nonneg (mul_nonneg (mul_nonneg hx.le hC) hE) hx.le))
    _ = C * x * (1 + x ^ 2 * E) := by ring
    _ ≤ C * x * (1 + X ^ 2 * E) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq hE)) (mul_nonneg hC hx.le)

/-- The genuine compact Volterra transforms converge to the Neumann complement. -/
theorem sameSignVolterraTransform_cutoffVolterraSource_tendsto {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => sameSignVolterraTransform (cutoffVolterraSource g hY R) x) atTop
      (𝓝 (g.physical x - neumannProjection g x)) := by
  have hB : Continuous (fun p : ℝ =>
      besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) := by
    have hF : Continuous (besselSeries 1) :=
      (show Differentiable ℂ (besselSeries 1) from
        fun z => (hasDerivAt_besselSeries 1 z).differentiableAt).continuous
    exact hF.comp (by fun_prop)
  have hi : Tendsto (fun R : ℝ => ∫ p in (0 : ℝ)..x,
      cutoffVolterraSource g hY R p * besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ)) atTop
      (𝓝 (∫ p in (0 : ℝ)..x, sameSignVolterraSource g hY p *
        besselSeries 1 ((-(x ^ 2 - p ^ 2) / 4 : ℝ) : ℂ))) := by
    simp only [intervalIntegral.integral_of_le hx.le]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => x * SchwartzMap.seminorm ℂ 0 0 (sameSignVolterraQuotientSchwartz g hY) *
        Real.exp (x ^ 2 / 4))
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact ((cutoffVolterraSource_contDiff g hY hR).continuous.mul hB).aestronglyMeasurable
    · apply Eventually.of_forall
      intro R
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact norm_cutoffVolterraSource_bessel_le g hY R hx.le le_rfl ⟨hp.1.le, hp.2⟩
    · exact integrableOn_const (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      exact (cutoffVolterraSource_tendsto g hY hp.1).mul_const _
  have ht := (cutoffVolterraSource_tendsto g hY hx).sub (hi.const_smul (x / 2))
  change Tendsto (fun R : ℝ => sameSignVolterraTransform (cutoffVolterraSource g hY R) x) atTop
    (𝓝 (sameSignVolterraTransform (sameSignVolterraSource g hY) x)) at ht
  rwa [sameSignVolterraTransform_source g hY hx] at ht

end

end Erdos287.KuznetsovRadial
