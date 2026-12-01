module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! An absolute Fourier inversion criterion from two genuine integrable derivatives. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

theorem fourier_two_jet_bound {f f1 f2 : ℝ → ℂ}
    (hf : Integrable f) (hf1 : Integrable f1) (hf2 : Integrable f2)
    (hD : ∀ s, HasDerivAt f (f1 s) s) (hD1 : ∀ s, HasDerivAt f1 (f2 s) s) (t : ℝ) :
    (1 + t ^ 2) * ‖𝓕 f t‖ ≤ (∫ s : ℝ, ‖f s‖) +
      (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖f2 s‖ := by
  have hd : deriv f = f1 := funext (fun s => (hD s).deriv)
  have hd1 : deriv f1 = f2 := funext (fun s => (hD1 s).deriv)
  have hF1 : 𝓕 f1 = fun t : ℝ => (2 * Real.pi * Complex.I * t) • 𝓕 f t := by
    simpa only [hd] using Real.fourier_deriv hf (fun s => (hD s).differentiableAt) (hd ▸ hf1)
  have hF2 : 𝓕 f2 = fun t : ℝ => (2 * Real.pi * Complex.I * t) • 𝓕 f1 t := by
    simpa only [hd1] using Real.fourier_deriv hf1 (fun s => (hD1 s).differentiableAt) (hd1 ▸ hf2)
  have h0 := Real.norm_fourier_le_integral_norm f t
  have h2 := Real.norm_fourier_le_integral_norm f2 t
  rw [hF2, hF1] at h2
  simp only [norm_smul] at h2
  have hn : ‖(2 * Real.pi * Complex.I * t : ℂ)‖ = 2 * Real.pi * |t| := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    norm_num
  rw [hn] at h2
  have ht : t ^ 2 * ‖𝓕 f t‖ ≤ (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖f2 s‖ := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < 4 * Real.pi ^ 2)).mpr
    convert h2 using 1
    rw [← sq_abs t]
    ring
  nlinarith

theorem integrable_fourier_of_two_jets {f f1 f2 : ℝ → ℂ}
    (hf : Integrable f) (hf1 : Integrable f1) (hf2 : Integrable f2)
    (hD : ∀ s, HasDerivAt f (f1 s) s) (hD1 : ∀ s, HasDerivAt f1 (f2 s) s) :
    Integrable (𝓕 f) := by
  let C := (∫ s : ℝ, ‖f s‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖f2 s‖
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  simpa only [mul_comm, C] using fourier_two_jet_bound hf hf1 hf2 hD hD1 t

end

end Erdos287.KuznetsovRadial
