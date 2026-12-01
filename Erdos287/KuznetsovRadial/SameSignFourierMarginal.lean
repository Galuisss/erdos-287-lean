import Erdos287.KuznetsovRadial.SameSignOrderInverse

/-! Genuine continuous L1 coordinate marginals of complex-plane Schwartz functions. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def schwartzSliceBudget (F : SchwartzMap ℂ ℂ) : ℝ :=
  (SchwartzMap.seminorm ℂ 0 0) F + (SchwartzMap.seminorm ℂ 2 0) F

lemma schwartzSliceBudget_nonneg (F : SchwartzMap ℂ ℂ) : 0 ≤ schwartzSliceBudget F := by
  exact add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

lemma norm_schwartz_horizontal_slice_le (F : SchwartzMap ℂ ℂ) (s t : ℝ) :
    ‖F ((s : ℂ) + (t : ℂ) * Complex.I)‖ ≤ schwartzSliceBudget F / (1 + t ^ 2) := by
  let z : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have h0 := SchwartzMap.norm_le_seminorm ℂ F z
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F 2 z
  have him : z.im = t := by simp [z, Complex.mul_im]
  have hn : t ^ 2 ≤ ‖z‖ ^ 2 := by
    have hh := Complex.abs_im_le_norm z
    rw [him] at hh
    nlinarith [sq_abs t, abs_nonneg t, norm_nonneg z]
  apply (le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  change ‖F z‖ * (1 + t ^ 2) ≤ _
  unfold schwartzSliceBudget
  nlinarith [mul_le_mul_of_nonneg_right hn (norm_nonneg (F z))]

def schwartzComplexMarginal (F : SchwartzMap ℂ ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ, F ((s : ℂ) + (t : ℂ) * Complex.I)

lemma integrable_schwartz_horizontal_slice (F : SchwartzMap ℂ ℂ) (s : ℝ) :
    Integrable (fun t : ℝ => F ((s : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : Continuous (fun t : ℝ => F ((s : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
  apply (integrable_inv_one_add_sq.const_mul (schwartzSliceBudget F)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    simpa only [div_eq_mul_inv] using norm_schwartz_horizontal_slice_le F s t)

theorem continuous_schwartzComplexMarginal (F : SchwartzMap ℂ ℂ) :
    Continuous (schwartzComplexMarginal F) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  unfold schwartzComplexMarginal
  apply continuousAt_of_dominated (bound := fun t : ℝ => schwartzSliceBudget F * (1 + t ^ 2)⁻¹)
  · exact Eventually.of_forall (fun r => (integrable_schwartz_horizontal_slice F r).aestronglyMeasurable)
  · exact Eventually.of_forall (fun r => Eventually.of_forall (fun t => by
      simpa only [div_eq_mul_inv] using norm_schwartz_horizontal_slice_le F r t))
  · exact integrable_inv_one_add_sq.const_mul _
  · exact Eventually.of_forall (fun t => by
      have hc : Continuous (fun r : ℝ => F ((r : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
      exact hc.continuousAt)

theorem integrable_schwartzComplexPlane (F : SchwartzMap ℂ ℂ) :
    Integrable (fun p : ℝ × ℝ => F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (volume.prod volume) := by
  have hh : Integrable ((F : ℂ → ℂ) ∘ Complex.measurableEquivRealProd.symm) (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable F.integrable
  rw [Measure.volume_eq_prod] at hh
  apply hh.congr
  exact Eventually.of_forall (fun p => by
    dsimp only [Function.comp_apply]
    have he : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
    rw [he])

theorem integrable_schwartzComplexMarginal (F : SchwartzMap ℂ ℂ) :
    Integrable (schwartzComplexMarginal F) := by
  exact (integrable_schwartzComplexPlane F).integral_prod_left

end

end Erdos287.KuznetsovRadial
