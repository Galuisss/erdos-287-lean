import Erdos287.KuznetsovRadial.SameSignHankelSchwartz
import Erdos287.KuznetsovRadial.SameSignQuadrants

/-! Half-plane polar Fubini for a genuine radial Schwartz source and a bounded weight. -/

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma integral_even_cosine_angle (F : ℝ → ℂ) (hF : Continuous F) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, F (r * Real.cos θ)) =
      (2 : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ) := by
  have hc : Continuous (fun θ : ℝ => F (r * Real.cos θ)) := by fun_prop
  have hn : (∫ θ in -Real.pi..(0 : ℝ), F (r * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ) := by
    have hh := intervalIntegral.integral_comp_neg
      (fun θ : ℝ => F (r * Real.cos θ)) (a := -Real.pi) (b := 0)
    simpa only [Real.cos_neg, neg_zero, neg_neg] using hh
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi),
    hn]
  ring

lemma integrable_radialWeightedPlane (R : SchwartzMap ℂ ℂ) (F : ℝ → ℂ)
    (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    Integrable (fun z : ℂ => R z * F z.re) := by
  have hc : Continuous (fun z : ℂ => R z * F z.re) := by fun_prop
  apply (R.integrable.norm.mul_const C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z.re) (norm_nonneg _))

lemma radialWeightedPlane_cartesian (R : SchwartzMap ℂ ℂ)
    (hR : ∀ z : ℂ, R z = R (‖z‖ : ℝ)) (F : ℝ → ℂ) (hF : Continuous F)
    {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ z : ℂ, R z * F z.re) = (2 : ℂ) *
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ), R ((x : ℂ) + (y : ℂ) * Complex.I) * F x := by
  let K : ℝ × ℝ → ℂ := fun p => R ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * F p.1
  have hi : Integrable K (volume.prod volume) := by
    have hh := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
      (integrable_radialWeightedPlane R F hF hbound)
    change Integrable (fun p : ℝ × ℝ =>
      R (Complex.measurableEquivRealProd.symm p) * F (Complex.measurableEquivRealProd.symm p).re)
      volume at hh
    simpa only [Function.comp_apply, K, Measure.volume_eq_prod,
      Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hh
  have he (x y : ℝ) : K (x, -y) = K (x, y) := by
    dsimp only [K]
    rw [hR ((x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I),
      hR ((x : ℂ) + (y : ℂ) * Complex.I)]
    have hh : (x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
        conj ((x : ℂ) + (y : ℂ) * Complex.I) := by simp
    rw [hh, Complex.norm_conj]
  have hc : (∫ z : ℂ, R z * F z.re) = ∫ p : ℝ × ℝ, K p ∂volume.prod volume := by
    have hh := Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
      (fun z : ℂ => R z * F z.re)
    simpa only [Function.comp_apply, K, Measure.volume_eq_prod,
      Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hh.symm
  rw [hc, integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_eq_positive_pair hx]
  simp only [he]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only [K]
  ring

lemma integrable_radialWeightedPolar (R : SchwartzMap ℂ ℂ) (F : ℝ → ℂ)
    (hF : Continuous F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    IntegrableOn (fun p : ℝ × ℝ => ((p.1 : ℂ) * R p.1) * F (p.1 * Real.cos p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
  have hr := (integrable_realAxisSchwartz_mul R).integrableOn (s := Ioi (0 : ℝ))
  have ha : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (by simp)
  have hc : Continuous (fun p : ℝ × ℝ =>
      ((p.1 : ℂ) * R p.1) * F (p.1 * Real.cos p.2)) := by fun_prop
  rw [IntegrableOn, ← Measure.prod_restrict]
  apply ((hr.norm.mul_const C).mul_prod ha).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  simp only [norm_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)

lemma radialWeightedPlane_polar (R : SchwartzMap ℂ ℂ)
    (hR : ∀ z : ℂ, R z = R (‖z‖ : ℝ)) (F : ℝ → ℂ) (hF : Continuous F)
    {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ z : ℂ, R z * F z.re) = (2 : ℂ) *
      ∫ r in Ioi (0 : ℝ), ((r : ℂ) * R r) *
        ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  trans ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ((p.1 : ℂ) * R p.1) * F (p.1 * Real.cos p.2) ∂volume.prod volume
  · rw [Measure.volume_eq_prod]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    rw [hR (Complex.polarCoord.symm p), Complex.norm_polarCoord_symm,
      abs_of_pos (show 0 < p.1 from hp.1)]
    have hre : (Complex.polarCoord.symm p).re = p.1 * Real.cos p.2 := by
      simp only [Complex.polarCoord_symm_apply, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre, Complex.real_smul]
    ring
  · rw [setIntegral_prod _ (integrable_radialWeightedPolar R F hF hbound)]
    simp only [Prod.fst, Prod.snd, integral_const_mul]
    simp_rw [integral_even_cosine_angle F hF]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    ring

/-- Actual radial Schwartz polar integration on the upper half-plane, with exact angular measure. -/
theorem radialSchwartz_halfPlanePolar (R : SchwartzMap ℂ ℂ)
    (hR : ∀ z : ℂ, R z = R (‖z‖ : ℝ)) (F : ℝ → ℂ) (hF : Continuous F)
    {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    (∫ r in Ioi (0 : ℝ), ((r : ℂ) * R r) *
      ∫ θ in (0 : ℝ)..Real.pi, F (r * Real.cos θ)) =
      ∫ x : ℝ, ∫ y in Ioi (0 : ℝ), R ((x : ℂ) + (y : ℂ) * Complex.I) * F x := by
  have hc := radialWeightedPlane_cartesian R hR F hF hbound
  have hp := radialWeightedPlane_polar R hR F hF hbound
  linear_combination (hc - hp) / 2

end
end Erdos287.DoubleHeight
