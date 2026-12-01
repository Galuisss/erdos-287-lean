import Erdos287.KuznetsovRadial.SameSignHyperbolicCoordinates

/-! Exact joint absolute integrability in the positive hyperbolic coordinates. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem lintegral_cosh_positive (f : ℝ → ℝ≥0∞) :
    (∫⁻ s : ℝ in Ioi 1, f s) =
      ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (Real.sinh u) * f (Real.cosh u) := by
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_cosh u).hasDerivWithinAt)
    (Real.cosh_injOn.mono Ioi_subset_Ici_self) f
  rw [cosh_image_positive] at hh
  rw [hh]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [abs_of_pos (Real.sinh_pos_iff.mpr hu)]

def coshPairPullback (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.sinh p.1 * Real.sinh p.2) • f (Real.cosh p.1, Real.cosh p.2)

lemma measurable_coshPairPullback {f : ℝ × ℝ → ℂ} (hf : Measurable f) :
    Measurable (coshPairPullback f) :=
  ((Real.continuous_sinh.measurable.comp measurable_fst).mul
    (Real.continuous_sinh.measurable.comp measurable_snd)).smul
    (hf.comp ((Real.continuous_cosh.measurable.comp measurable_fst).prodMk
      (Real.continuous_cosh.measurable.comp measurable_snd)))

theorem lintegral_enorm_coshPairPullback (f : ℝ × ℝ → ℂ) :
    (∫⁻ u : ℝ in Ioi 0, ∫⁻ v : ℝ in Ioi 0, ‖coshPairPullback f (u, v)‖ₑ) =
      ∫⁻ s : ℝ in Ioi 1, ∫⁻ t : ℝ in Ioi 1, ‖f (s, t)‖ₑ := by
  rw [lintegral_cosh_positive]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [lintegral_cosh_positive, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [coshPairPullback]
  rw [← ofReal_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.sinh_pos_iff.mpr hu) (Real.sinh_pos_iff.mpr hv)),
    ENNReal.ofReal_mul (mul_nonneg (Real.sinh_pos_iff.mpr hu).le (Real.sinh_pos_iff.mpr hv).le),
    ENNReal.ofReal_mul (Real.sinh_pos_iff.mpr hu).le, ofReal_norm, mul_assoc]

/-- The full two-variable change preserves actual absolute integrability, including singular kernels. -/
theorem integrable_coshPairPullback {f : ℝ × ℝ → ℂ} (hm : Measurable f)
    (hi : Integrable f ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ))))) :
    Integrable (coshPairPullback f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine ⟨(measurable_coshPairPullback hm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ (measurable_coshPairPullback hm).enorm.aemeasurable,
    lintegral_enorm_coshPairPullback, ← lintegral_prod _ hm.enorm.aemeasurable]
  exact hi.2

end

end Erdos287.KuznetsovRadial
