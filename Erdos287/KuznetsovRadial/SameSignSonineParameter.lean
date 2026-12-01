import Erdos287.KuznetsovRadial.SameSignKGCutoffIdentity

/-! Fixed-interval parameter integration for the genuine Sonine cutoff kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

lemma cosineIntervalAverage_eq_unitInterval (D p s : ℝ) :
    cosineIntervalAverage (sonineBesselKernel p s) D s =
      (D * s : ℝ) • ∫ r : ℝ in 0..1,
        watsonCosineDensity (D * s * r) * sonineBesselKernel p s (s * r) := by
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (f := fun r : ℝ => watsonCosineDensity (D * r) * sonineBesselKernel p s r)
    (a := 0) (b := 1) s
  simp only [mul_zero, mul_one] at hh
  rw [cosineIntervalAverage, ← hh, smul_smul]
  simp only [mul_assoc]

lemma continuous_sonineBesselKernel_joint :
    Continuous (fun p : ℝ × ℝ × ℝ => sonineBesselKernel p.1 p.2.1 p.2.2) := by
  have hF : Continuous (besselSeries 1) :=
    (show Differentiable ℂ (besselSeries 1) from
      fun z => (hasDerivAt_besselSeries 1 z).differentiableAt).continuous
  exact hF.comp (by fun_prop)

/-- Parameter measurability is proved on a fixed unit interval, including its zero endpoint. -/
theorem stronglyMeasurable_cosineIntervalAverage_parameter
    {p σ : ℝ → ℝ} (hp : Continuous p) (hσ : Continuous σ) (D : ℝ) :
    StronglyMeasurable (fun s : ℝ =>
      cosineIntervalAverage (sonineBesselKernel (p s) (σ s)) D (σ s)) := by
  have hF : Continuous (besselSeries 1) :=
    (show Differentiable ℂ (besselSeries 1) from
      fun z => (hasDerivAt_besselSeries 1 z).differentiableAt).continuous
  have harg : Continuous (fun sr : ℝ × ℝ =>
      ((-((p sr.1) ^ 2 * ((σ sr.1) ^ 2 - (σ sr.1 * sr.2) ^ 2) / 4) : ℝ) : ℂ)) := by
    fun_prop
  have hK : Continuous (fun sr : ℝ × ℝ =>
      sonineBesselKernel (p sr.1) (σ sr.1) (σ sr.1 * sr.2)) := hF.comp harg
  have hc : Continuous (fun sr : ℝ × ℝ =>
      watsonCosineDensity (D * σ sr.1 * sr.2) *
        sonineBesselKernel (p sr.1) (σ sr.1) (σ sr.1 * sr.2)) :=
    (continuous_watsonCosineDensity.comp
      ((continuous_const.mul (hσ.comp continuous_fst)).mul continuous_snd)).mul hK
  have hm := hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have hs := ((continuous_const : Continuous (fun _ : ℝ => D)).mul hσ).stronglyMeasurable.smul hm
  simp_rw [cosineIntervalAverage_eq_unitInterval,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hs

end

end Erdos287.KuznetsovRadial
