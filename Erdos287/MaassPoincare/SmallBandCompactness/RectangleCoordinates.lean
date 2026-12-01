module

public import Erdos287.MaassPoincare.CoordinateIntegration

@[expose] public section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def rectangle (J Y : Set ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ J ∧ z.im ∈ Y}

lemma measurableSet_rectangle {J Y : Set ℝ} (hJ : MeasurableSet J) (hY : MeasurableSet Y) :
    MeasurableSet (rectangle J Y) :=
  (UpperHalfPlane.continuous_re.measurable hJ).inter
    (UpperHalfPlane.continuous_im.measurable hY)

def planarAreaIntegrand (f : UpperHalfPlane → E) (w : ℂ) : E :=
  (1 / w.im ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex w)

def productAreaIntegrand (f : UpperHalfPlane → E) (p : ℝ × ℝ) : E :=
  planarAreaIntegrand f (Complex.measurableEquivRealProd.symm p)

lemma planarAreaIntegrand_coe (f : UpperHalfPlane → E) (z : UpperHalfPlane) :
    planarAreaIntegrand f z = hyperbolicDensity z • f z := by
  rw [planarAreaIntegrand, UpperHalfPlane.ofComplex_apply, NNReal.smul_def,
    hyperbolicDensity_coe, UpperHalfPlane.coe_im]

lemma integral_hyperbolic_eq_planar (f : UpperHalfPlane → E) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    (∫ z in D, f z) = ∫ w in ((↑) : UpperHalfPlane → ℂ) '' D, planarAreaIntegrand f w := by
  rw [UpperHalfPlane.volume_def]
  change (∫ z in D, f z ∂(volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul measurable_hyperbolicDensity f hD]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      planarAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) :=
    funext (fun z => (planarAreaIntegrand_coe f z).symm)
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integral_comp UpperHalfPlane.measurableEmbedding_coe _

lemma integrable_hyperbolic_iff_planar (f : UpperHalfPlane → E) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    IntegrableOn f D ↔ IntegrableOn (planarAreaIntegrand f) (((↑) : UpperHalfPlane → ℂ) '' D) := by
  change Integrable f (volume.restrict D) ↔
    Integrable (planarAreaIntegrand f) (volume.restrict (UpperHalfPlane.coe '' D))
  rw [UpperHalfPlane.volume_def]
  change Integrable f (((volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))).restrict D) ↔ _
  rw [restrict_withDensity hD, integrable_withDensity_iff_integrable_smul measurable_hyperbolicDensity]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      planarAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) :=
    funext (fun z => (planarAreaIntegrand_coe f z).symm)
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe

lemma coe_rectangle {J Y : Set ℝ} (hY : Y ⊆ Ioi (0 : ℝ)) :
    ((↑) : UpperHalfPlane → ℂ) '' rectangle J Y =
      Complex.measurableEquivRealProd ⁻¹' (J ×ˢ Y) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    exact ⟨⟨w, hY hw.2⟩, hw, rfl⟩

lemma integrable_rectangle_iff_product {J Y : Set ℝ} (hJ : MeasurableSet J)
    (hY : MeasurableSet Y) (hYpos : Y ⊆ Ioi (0 : ℝ)) (f : UpperHalfPlane → E) :
    IntegrableOn f (rectangle J Y) ↔
      Integrable (productAreaIntegrand f) ((volume.restrict J).prod (volume.restrict Y)) := by
  rw [integrable_hyperbolic_iff_planar f _ (measurableSet_rectangle hJ hY), coe_rectangle hYpos]
  have he : productAreaIntegrand f ∘ Complex.measurableEquivRealProd = planarAreaIntegrand f := by
    funext w
    simp only [productAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  have hh := Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding (s := J ×ˢ Y) (f := productAreaIntegrand f)
  simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hh

lemma integral_rectangle_eq_product {J Y : Set ℝ} (hJ : MeasurableSet J)
    (hY : MeasurableSet Y) (hYpos : Y ⊆ Ioi (0 : ℝ)) (f : UpperHalfPlane → E) :
    (∫ z in rectangle J Y, f z) =
      ∫ p : ℝ × ℝ, productAreaIntegrand f p ∂(volume.restrict J).prod (volume.restrict Y) := by
  rw [integral_hyperbolic_eq_planar f _ (measurableSet_rectangle hJ hY), coe_rectangle hYpos]
  have he : productAreaIntegrand f ∘ Complex.measurableEquivRealProd = planarAreaIntegrand f := by
    funext w
    simp only [productAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  simp only [Function.comp_apply]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

end

end Erdos287.MaassPoincare.SmallBandCompactness
