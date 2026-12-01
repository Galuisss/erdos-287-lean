module

public import Erdos287.LogTanhFourier.SechAlgebra

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform

/-- Absolute convergence and the Fourier integral of the hyperbolic secant. -/
lemma sech_fourier_integral (w : ℝ) :
    Integrable (fun u : ℝ =>
      Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) * (Real.cosh u : ℂ)⁻¹) ∧
    (∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) *
      (Real.cosh u : ℂ)⁻¹) = ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) := by
  let G : ℝ → ℂ := fun y =>
    (y : ℂ) ^ (sechBetaParameter w - 1) * (1 + (y : ℂ)) ^ (-1 : ℂ)
  let F : ℝ → ℂ := fun v => Real.exp v • G (Real.exp v)
  have hb := TauCetiPort.Beta.secondBeta (s := sechBetaParameter w) (a := 1)
    (by rw [sechBetaParameter_re]; norm_num)
    (by rw [sechBetaParameter_re]; norm_num)
  have hi : Integrable F := (integrable_comp_exp G).mpr hb.1
  have hpoint (u : ℝ) : (2 : ℝ) • F (2 * u) =
      Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) * (Real.cosh u : ℂ)⁻¹ := by
    dsimp only [F, G]
    rw [smul_smul]
    exact sech_beta_pullback w u
  constructor
  · exact ((hi.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).smul (2 : ℝ)).congr
      (Filter.Eventually.of_forall hpoint)
  · calc
      _ = ∫ u : ℝ, (2 : ℝ) • F (2 * u) := integral_congr_ae
        (Filter.Eventually.of_forall (fun u => (hpoint u).symm))
      _ = (2 : ℝ) • (|(2 : ℝ)⁻¹| • ∫ v : ℝ, F v) := by
        rw [integral_smul, Measure.integral_comp_mul_left]
      _ = ∫ v : ℝ, F v := by norm_num [smul_smul]; ring
      _ = ∫ y in Ioi (0 : ℝ), G y := integral_comp_exp G
      _ = Complex.Gamma (sechBetaParameter w) *
          Complex.Gamma (1 - sechBetaParameter w) := by
        simpa only [Complex.Gamma_one, div_one] using hb.2
      _ = _ := sech_beta_gamma w

lemma integrable_sech_complex : Integrable (fun u : ℝ => (Real.cosh u : ℂ)⁻¹) := by
  simpa using (sech_fourier_integral 0).1

lemma integrable_sech : Integrable (fun u : ℝ => (Real.cosh u)⁻¹) := by
  exact_mod_cast integrable_sech_complex.re

/-- Mathlib's Fourier convention for the hyperbolic secant. -/
lemma fourier_sech (w : ℝ) :
    𝓕 (fun u : ℝ => (Real.cosh u : ℂ)⁻¹) w =
      ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simpa only [smul_eq_mul] using (sech_fourier_integral w).2

end
end Erdos287.KuznetsovRadial
