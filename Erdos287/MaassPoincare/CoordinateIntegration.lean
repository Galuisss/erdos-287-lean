module

public import Erdos287.MaassPoincare.SurfaceInnerProduct
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

def hyperbolicDensity (z : UpperHalfPlane) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

lemma measurable_hyperbolicDensity : Measurable hyperbolicDensity := by
  unfold hyperbolicDensity
  fun_prop

/-- The coordinate integrand with the actual hyperbolic density. -/
def complexAreaIntegrand (f : UpperHalfPlane → ℂ) (w : ℂ) : ℂ :=
  (1 / w.im ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex w)

lemma hyperbolicDensity_coe (z : UpperHalfPlane) :
    (hyperbolicDensity z : ℝ) = 1 / z.im ^ 2 := by
  simp only [hyperbolicDensity, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_mk, one_div, inv_pow]

lemma complexAreaIntegrand_coe (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    complexAreaIntegrand f z = hyperbolicDensity z • f z := by
  rw [complexAreaIntegrand, UpperHalfPlane.ofComplex_apply, NNReal.smul_def, hyperbolicDensity_coe, UpperHalfPlane.coe_im]

lemma coe_base_measurePreserving :
    MeasurePreserving ((↑) : UpperHalfPlane → ℂ) (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
  ⟨UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩

lemma coe_restrict_base_measurePreserving (D : Set UpperHalfPlane) :
    MeasurePreserving ((↑) : UpperHalfPlane → ℂ)
      ((volume.comap UpperHalfPlane.coe).restrict D)
      (volume.restrict (((↑) : UpperHalfPlane → ℂ) '' D)) := by
  have hh := coe_base_measurePreserving.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe D
  rw [Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
    inter_eq_self_of_subset_left (image_subset_range _ _)] at hh
  exact hh

/-- Exact Bochner change of coordinates from hyperbolic area to weighted planar Lebesgue area. -/
lemma integral_hyperbolic_eq_complex (f : UpperHalfPlane → ℂ) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    (∫ z in D, f z) =
      ∫ w in ((↑) : UpperHalfPlane → ℂ) '' D, complexAreaIntegrand f w := by
  rw [UpperHalfPlane.volume_def]
  change (∫ z in D, f z ∂(volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul measurable_hyperbolicDensity f hD]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      complexAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) := by
    funext z
    exact (complexAreaIntegrand_coe f z).symm
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integral_comp UpperHalfPlane.measurableEmbedding_coe _

lemma integrableOn_hyperbolic_iff_complex (f : UpperHalfPlane → ℂ) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    IntegrableOn f D ↔ IntegrableOn (complexAreaIntegrand f) (((↑) : UpperHalfPlane → ℂ) '' D) := by
  change Integrable f (volume.restrict D) ↔
    Integrable (complexAreaIntegrand f) (volume.restrict (UpperHalfPlane.coe '' D))
  rw [UpperHalfPlane.volume_def]
  change Integrable f (((volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))).restrict D) ↔ _
  rw [restrict_withDensity hD, integrable_withDensity_iff_integrable_smul measurable_hyperbolicDensity]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      complexAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) := by
    funext z
    exact (complexAreaIntegrand_coe f z).symm
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe

lemma coe_standardStrip : ((↑) : UpperHalfPlane → ℂ) '' standardStrip =
    Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · intro hw
    change (0 ≤ w.re ∧ w.re < 1) ∧ 0 < w.im at hw
    exact ⟨⟨w, hw.2⟩, hw.1, rfl⟩

/-- The actual real-coordinate area integrand on the standard cusp rectangle. -/
def coordinateAreaIntegrand (f : UpperHalfPlane → ℂ) (p : ℝ × ℝ) : ℂ :=
  complexAreaIntegrand f (Complex.measurableEquivRealProd.symm p)

lemma integrable_coordinateAreaIntegrand {f : UpperHalfPlane → ℂ}
    (hf : IntegrableOn f standardStrip) :
    Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc := (integrableOn_hyperbolic_iff_complex f standardStrip measurableSet_standardStrip).mp hf
  rw [coe_standardStrip] at hc
  have he : (coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd) = complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he] at hc
  have hh := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mp hc
  change Integrable (coordinateAreaIntegrand f)
    (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) at hh
  simpa only [Measure.volume_eq_prod, Measure.prod_restrict] using hh

/-- Fubini's formula for the actual width-one strip and area `dx dy / y²`. -/
lemma integral_standardStrip_eq_iterated {f : UpperHalfPlane → ℂ}
    (hf : IntegrableOn f standardStrip) :
    (∫ z in standardStrip, f z) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        (1 / y ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  rw [integral_hyperbolic_eq_complex f standardStrip measurableSet_standardStrip, coe_standardStrip]
  have he : (coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd) = complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  simp only [Function.comp_apply]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ p : ℝ × ℝ, coordinateAreaIntegrand f p
      ∂volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (integrable_coordinateAreaIntegrand hf)]
  rfl

end

end Erdos287.MaassPoincare
