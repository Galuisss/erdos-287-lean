import Erdos287.KuznetsovRadial.SameSignSchwartzHeat

/-! Absolute Fourier inversion for every genuine hyperbolic Schwartz source and heat derivative. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem integrable_fourier_of_second_derivative {f g h : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hfg : ∀ u : ℝ, HasDerivAt f (g u) u) (hgh : ∀ u : ℝ, HasDerivAt g (h u) u) :
    Integrable (𝓕 f) := by
  have hd1 : deriv f = g := funext (fun u => (hfg u).deriv)
  have hd2 : deriv g = h := funext (fun u => (hgh u).deriv)
  have hF1 := Real.fourier_deriv hf (fun u => (hfg u).differentiableAt) (by rw [hd1]; exact hg)
  have hF2 := Real.fourier_deriv hg (fun u => (hgh u).differentiableAt) (by rw [hd2]; exact hh)
  rw [hd1] at hF1
  rw [hd2] at hF2
  let C : ℝ := (∫ u : ℝ, ‖f u‖) + ∫ u : ℝ, ‖h u‖
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun w => by
    have hA : ‖(2 * Real.pi * Complex.I * (w : ℂ) : ℂ)‖ = 2 * Real.pi * |w| := by
      simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hE : 𝓕 h w = (2 * Real.pi * Complex.I * (w : ℂ)) *
        ((2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 f w) := by
      rw [congrFun hF2 w, congrFun hF1 w]
      rfl
    have h2 := Real.norm_fourier_le_integral_norm h w
    rw [hE, norm_mul, hA, norm_mul, hA] at h2
    have h0 := Real.norm_fourier_le_integral_norm f w
    have hpi : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2' : w ^ 2 * ‖𝓕 f w‖ ≤ ∫ u : ℝ, ‖h u‖ := by
      calc
        _ ≤ (2 * Real.pi) ^ 2 * (w ^ 2 * ‖𝓕 f w‖) :=
          le_mul_of_one_le_left (by positivity) hpi
        _ = (2 * Real.pi * |w|) * ((2 * Real.pi * |w|) * ‖𝓕 f w‖) := by rw [← sq_abs w]; ring
        _ ≤ _ := h2
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 1 + w ^ 2)).mpr
    dsimp only [C]
    nlinarith)

theorem integrable_schwartzCoshVector_fourier (F : SchwartzMap ℝ ℂ) :
    Integrable (𝓕 (schwartzCoshVector F)) :=
  integrable_fourier_of_second_derivative (integrable_schwartzCoshVector F)
    (integrable_schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ F))
    (integrable_schwartzCoshVector (schwartzHeatJet (SchwartzMap.derivCLM ℂ ℂ F)))
    (hasDerivAt_schwartzCoshVector F) (hasDerivAt_schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ F))

theorem integrable_schwartzHeatVector_fourier (F : SchwartzMap ℝ ℂ) :
    Integrable (𝓕 (schwartzHeatVector F)) :=
  integrable_fourier_of_second_derivative (integrable_schwartzHeatVector F)
    (integrable_schwartzCoshVector (schwartzHeatJet F))
    (integrable_schwartzHeatVector (SchwartzMap.derivCLM ℂ ℂ (schwartzHeatJet F)))
    (hasDerivAt_schwartzHeatVector F) (hasDerivAt_schwartzCoshVector (schwartzHeatJet F))

end

end Erdos287.KuznetsovRadial
