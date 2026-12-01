module

public import Erdos287.SpectralGap.HighStripCoordinates

@[expose] public section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma coe_highStrip {b : ℝ} (hb : 0 < b) :
    ((↑) : UpperHalfPlane → ℂ) '' highStrip b =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ici b) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    exact ⟨⟨w, hb.trans_le hw.2⟩, hw, rfl⟩

/-- The genuine hyperbolic cusp strip and its weighted Euclidean product have the same
Bochner-integrable functions, in both directions. -/
lemma integrable_highStrip_iff_coordinate {b : ℝ} (hb : 0 < b)
    (f : UpperHalfPlane → ℂ) :
    IntegrableOn f (highStrip b) ↔ Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ici b))) := by
  rw [integrableOn_hyperbolic_iff_complex f _ (measurableSet_highStrip b), coe_highStrip hb]
  have he : coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd =
      complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  have hh := Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding
      (s := Ico (0 : ℝ) 1 ×ˢ Ici b) (f := coordinateAreaIntegrand f)
  simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hh

theorem integral_highStrip_eq_iterated {b : ℝ} (hb : 0 < b)
    {f : UpperHalfPlane → ℂ} (hf : IntegrableOn f (highStrip b)) :
    (∫ z in highStrip b, f z) = ∫ y in Ici b, ∫ x in Ico (0 : ℝ) 1,
      (1 / y ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  rw [integral_hyperbolic_eq_complex f _ (measurableSet_highStrip b), coe_highStrip hb]
  have he : coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd =
      complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  simp only [Function.comp_apply]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ p : ℝ × ℝ, coordinateAreaIntegrand f p
    ∂volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ici b)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ ((integrable_highStrip_iff_coordinate hb f).mp hf)]
  rfl

lemma heightLift_integrable_sq {b : ℝ} (hb : 0 < b) {φ : ℝ → ℂ}
    (hI : IntegrableOn (fun y => (1 / y ^ 2) * ‖φ y‖ ^ 2) (Ici b)) :
    IntegrableOn (fun z : UpperHalfPlane => ‖φ z.im‖ ^ 2) (highStrip b) := by
  have hIc := Complex.ofRealCLM.integrable_comp hI
  have hp := hIc.comp_snd (volume.restrict (Ico (0 : ℝ) 1))
  have hc : IntegrableOn (fun z : UpperHalfPlane => (‖φ z.im‖ ^ 2 : ℂ)) (highStrip b) := by
    apply (integrable_highStrip_iff_coordinate hb _).mpr
    apply hp.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)] with p hp
    have hy := hb.trans_le hp
    have him : (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
      rfl
    change (((1 / p.2 ^ 2) * ‖φ p.2‖ ^ 2 : ℝ) : ℂ) =
      (1 / p.2 ^ 2 : ℝ) • (‖φ (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im‖ ^ 2 : ℂ)
    rw [him, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  convert hc.re using 1
  funext z
  change ‖φ z.im‖ ^ 2 = ((‖φ z.im‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

end

end Erdos287.SpectralGap
