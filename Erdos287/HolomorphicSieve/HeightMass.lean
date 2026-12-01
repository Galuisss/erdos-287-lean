module

public import Erdos287.MaassPoincare.CoordinateIntegration
public import Erdos287.MaassPoincare.SurfaceL2Lift

/-! Exact vertical square mass for the genuine hyperbolic cusp strip. -/

@[expose] public section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare

def heightDensity (F : UpperHalfPlane → ℂ) (y : ℝ) : ℝ :=
  (1 / y ^ 2) * ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2

lemma heightDensity_nonneg (F : UpperHalfPlane → ℂ) (y : ℝ) : 0 ≤ heightDensity F y := by
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))

lemma heightDensity_integrable_and_integral {F : UpperHalfPlane → ℂ} {b : ℝ} (hb : 0 < b)
    (hi : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    IntegrableOn (heightDensity F) (Ici b) ∧
      (∫ y in Ici b, heightDensity F y) = ∫ z in highStrip b, ‖F z‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ := H.indicator (fun z => ‖F z‖ ^ 2)
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : IntegrableOn f standardStrip := by
    change Integrable (H.indicator (fun z => ‖F z‖ ^ 2)) (volume.restrict standardStrip)
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact hi
  have hfc : IntegrableOn (fun z => (f z : ℂ)) standardStrip := Complex.ofRealCLM.integrable_comp hf
  have hcoord := integrable_coordinateAreaIntegrand hfc
  have heval (x y : ℝ) (hy : 0 < y) :
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y) =
        ((if b ≤ y then (1 / y ^ 2 : ℝ) * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) := by
    have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    change (1 / y ^ 2 : ℝ) •
      ((if b ≤ (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im then
        ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) = _
    rw [him]
    split_ifs <;> simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero]
  let g : ℝ → ℝ := (Ici b).indicator (heightDensity F)
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)) = (g y : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x y hy), integral_complex_ofReal]
    change _ = ((if b ≤ y then heightDensity F y else 0 : ℝ) : ℂ)
    by_cases hby : b ≤ y
    · simp only [hby, ↓reduceIte, integral_const_mul, heightDensity]
    · simp only [hby, ↓reduceIte, integral_zero]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)).re = g y
    rw [hinner y hy, Complex.ofReal_re]
  have hsub : Ici b ⊆ Ioi (0 : ℝ) := fun y hy => hb.trans_le hy
  have ht : IntegrableOn (heightDensity F) (Ici b) := by
    change Integrable ((Ici b).indicator (heightDensity F)) (volume.restrict (Ioi (0 : ℝ))) at hg
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left hsub] at hg
    exact hg
  refine ⟨ht, ?_⟩
  have hgi : (∫ y in Ioi (0 : ℝ), g y) = ∫ z in standardStrip, f z := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
      (integral_standardStrip_eq_iterated hfc).symm
  change (∫ y in Ici b, heightDensity F y) = _
  have hgint : (∫ y in Ioi (0 : ℝ), g y) = ∫ y in Ici b, heightDensity F y := by
    change (∫ y in Ioi (0 : ℝ), (Ici b).indicator (heightDensity F) y) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left hsub]
  rw [← hgint, hgi]
  change (∫ z in standardStrip, H.indicator (fun z => ‖F z‖ ^ 2) z) = _
  rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
  rfl

end

end Erdos287.HolomorphicSieve
