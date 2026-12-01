module

public import Erdos287.MaassPoincare.SurfaceL2Lift
public import Erdos287.MaassPoincare.CoordinateIntegration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

lemma measurable_ofComplex_chart : Measurable UpperHalfPlane.ofComplex := by
  classical
  let U : Set ℂ := {w | 0 < w.im}
  have hU : MeasurableSet U := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hp : ContinuousOn UpperHalfPlane.ofComplex U := by
    intro w hw
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hw).continuousAt.continuousWithinAt
  have hm := hp.measurable_piecewise
    (continuous_const (y := UpperHalfPlane.ofComplex 0)).continuousOn hU
  have he : U.piecewise UpperHalfPlane.ofComplex (fun _ => UpperHalfPlane.ofComplex 0) =
      UpperHalfPlane.ofComplex := by
    funext w
    by_cases hw : w ∈ U
    · exact Set.piecewise_eq_of_mem U _ _ hw
    · rw [Set.piecewise_eq_of_notMem U _ _ hw]
      exact (UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos (not_lt.mp hw) (by simp)).symm
  rwa [he] at hm

/-- The actual measurable real-coordinate lift of a quotient `L²` vector. -/
noncomputable def coordinateL2Lift {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) (p : ℝ × ℝ) : ℂ :=
  surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)

lemma coordinateL2Lift_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) : Measurable (coordinateL2Lift u) :=
  (surfaceL2Lift_measurable u).comp (measurable_ofComplex_chart.comp
    (Complex.measurableEquivRealProd.symm.measurable))

/-- Restriction of the hyperbolic coordinate change to a genuine positive-height rectangle. -/
lemma integrable_coordinateAreaIntegrand_rectangle {f : UpperHalfPlane → ℂ} {b B : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (standardStrip ∩ {z | b ≤ z.im ∧ z.im ≤ B})) :
    Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc b B))) := by
  let D : Set UpperHalfPlane := standardStrip ∩ {z | b ≤ z.im ∧ z.im ≤ B}
  have hD : MeasurableSet D := measurableSet_standardStrip.inter
    (((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const)).measurableSet)
  have hc := (integrableOn_hyperbolic_iff_complex f D hD).mp hf
  have he : ((↑) : UpperHalfPlane → ℂ) '' D =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ (Icc b B ∩ Ioi 0)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, hz.2, z.im_pos⟩
    · intro hw
      exact ⟨⟨w, hw.2.2⟩, ⟨hw.1, hw.2.1⟩, rfl⟩
  rw [he] at hc
  have heF : coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd = complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← heF] at hc
  have hh := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mp hc
  change Integrable (coordinateAreaIntegrand f)
    (volume.restrict (Ico (0 : ℝ) 1 ×ˢ (Icc b B ∩ Ioi 0))) at hh
  have hsub : Icc b B ⊆ Ioi (0 : ℝ) := fun _ hy => hb.trans_le hy.1
  rw [inter_eq_left.mpr hsub] at hh
  simpa only [Measure.volume_eq_prod, Measure.prod_restrict] using hh

/-- The actual measurable lift is square integrable in unweighted real coordinates on each genuine
compact positive-height cusp rectangle. -/
lemma coordinateL2Lift_integrable_sq_rectangle {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b B : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => ‖coordinateL2Lift u p‖ ^ 2)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc b B))) := by
  let D : Set UpperHalfPlane := standardStrip ∩ {z | b ≤ z.im ∧ z.im ≤ B}
  have hD : MeasurableSet D := measurableSet_standardStrip.inter
    (((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const)).measurableSet)
  have hi : IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) D :=
    (surfaceL2Lift_integrable_sq_highStrip hN u hb).mono_set (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hweight : IntegrableOn (fun z => z.im ^ 2 * ‖surfaceL2Lift u z‖ ^ 2) D := by
    apply hi.bdd_mul (UpperHalfPlane.continuous_im.pow 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ z.im_pos.le hz.2.2 2
  have hcomplex : IntegrableOn (fun z => ((z.im ^ 2 * ‖surfaceL2Lift u z‖ ^ 2 : ℝ) : ℂ)) D :=
    Complex.ofRealCLM.integrable_comp hweight
  have hc := integrable_coordinateAreaIntegrand_rectangle hb hcomplex
  have hr := hc.re
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hr ⊢
  apply IntegrableOn.congr_fun hr _ (measurableSet_Ico.prod measurableSet_Icc)
  intro p hp
  have hy : 0 < p.2 := hb.trans_le hp.2.1
  have him : (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
    rfl
  change ((1 / p.2 ^ 2 : ℝ) •
    (((UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im ^ 2 *
      ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.smul_re, Complex.ofReal_re, him]
  change (1 / p.2 ^ 2 : ℝ) * (p.2 ^ 2 *
    ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2) =
      ‖surfaceL2Lift u (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2
  field_simp

lemma coordinateL2Lift_memLp_rectangle {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b B : ℝ} (hb : 0 < b) :
    MemLp (coordinateL2Lift u) 2
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc b B))) :=
  (memLp_two_iff_integrable_sq_norm (coordinateL2Lift_measurable u).aestronglyMeasurable).mpr
    (coordinateL2Lift_integrable_sq_rectangle hN u hb)

end Erdos287.MaassPoincare
