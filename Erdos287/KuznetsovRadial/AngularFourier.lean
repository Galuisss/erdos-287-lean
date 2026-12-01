module

public import Erdos287.KuznetsovRadial.FourierJets
public import Mathlib.Analysis.Fourier.Inversion

/-! The exact angular Fourier density used to remove physical product cutoffs. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

def angularFourierDensity (χ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • 𝓕 χ (s / (2 * Real.pi))

theorem continuous_angularFourierDensity {χ : ℝ → ℂ} (hχ : Integrable χ) :
    Continuous (angularFourierDensity χ) := by
  have hF : Continuous (𝓕 χ) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hχ
  exact (continuous_const : Continuous (fun _ : ℝ => (1 / (2 * Real.pi) : ℝ))).smul
    (hF.comp (continuous_id.div_const (2 * Real.pi)))

theorem angularFourierDensity_eq_integral (χ : ℝ → ℂ) (s : ℝ) :
    angularFourierDensity χ s = (1 / (2 * Real.pi) : ℝ) •
      ∫ d : ℝ, χ d * Complex.exp (-Complex.I * (s : ℂ) * (d : ℂ)) := by
  rw [angularFourierDensity, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro d
  dsimp only
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have he : (((-2 * Real.pi * ((s / (2 * Real.pi)) * d) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * (s : ℂ) * (d : ℂ) := by
    push_cast
    field_simp
  rw [he]
  exact mul_comm _ _

theorem angularFourierDensity_integrable {χ : ℝ → ℂ} (hF : Integrable (𝓕 χ)) :
    Integrable (angularFourierDensity χ) := by
  have hi := (hF.comp_mul_right' (show (2 * Real.pi : ℝ)⁻¹ ≠ 0 by positivity)).smul
    (1 / (2 * Real.pi) : ℝ)
  apply hi.congr
  apply Eventually.of_forall
  intro s
  simp only [angularFourierDensity, Pi.smul_apply, div_eq_mul_inv]

theorem angularFourierDensity_mass {χ : ℝ → ℂ} (hχ : Integrable χ) (hF : Integrable (𝓕 χ))
    (hc : ContinuousAt χ 0) : (∫ s : ℝ, angularFourierDensity χ s) = χ 0 := by
  have hinv := hχ.fourierInv_fourier_eq hF hc
  have hzero : (∫ w : ℝ, 𝓕 χ w) = χ 0 := by
    simpa only [Real.fourierInv_eq', RCLike.inner_apply, zero_mul, mul_zero, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_smul] using hinv
  change (∫ s : ℝ, (1 / (2 * Real.pi) : ℝ) • 𝓕 χ (s / (2 * Real.pi))) = _
  simp only [div_eq_mul_inv]
  rw [integral_smul, show (fun s : ℝ => 𝓕 χ (s * (2 * Real.pi)⁻¹)) =
      (fun s : ℝ => 𝓕 χ ((2 * Real.pi)⁻¹ * s)) by ext s; rw [mul_comm],
    Measure.integral_comp_mul_left, inv_inv, abs_of_pos (show 0 < 2 * Real.pi by positivity),
    smul_smul, show (1 * (2 * Real.pi)⁻¹) * (2 * Real.pi) = 1 by field_simp, one_smul]
  exact hzero

end

end Erdos287.KuznetsovRadial
