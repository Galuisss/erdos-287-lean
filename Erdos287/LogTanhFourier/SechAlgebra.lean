module

public import Erdos287.TauCetiPort.Beta.SecondKind
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 500000

/-- The beta parameter corresponding to the mathlib Fourier frequency. -/
def sechBetaParameter (w : ℝ) : ℂ := 1 / 2 - (Real.pi * w : ℝ) * Complex.I

lemma sechBetaParameter_re (w : ℝ) : (sechBetaParameter w).re = 1 / 2 := by
  simp [sechBetaParameter]

lemma sech_exp_quotient (u : ℝ) :
    2 * Real.exp u / (1 + Real.exp (2 * u)) = (Real.cosh u)⁻¹ := by
  rw [Real.cosh_eq, Real.exp_neg,
    show Real.exp (2 * u) = Real.exp u ^ 2 by rw [two_mul, Real.exp_add, pow_two]]
  have he := Real.exp_pos u
  field_simp
  <;> ring

lemma sech_beta_pullback (w u : ℝ) :
    (2 * Real.exp (2 * u)) •
        ((Real.exp (2 * u) : ℂ) ^ (sechBetaParameter w - 1) *
          (1 + (Real.exp (2 * u) : ℂ)) ^ (-1 : ℂ)) =
      Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) * (Real.cosh u : ℂ)⁻¹ := by
  have he : (Real.exp (2 * u) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_ne_zero (2 * u))
  have hp : ((2 * u : ℝ) : ℂ) * (sechBetaParameter w - 1) =
      ((-u : ℝ) : ℂ) + ↑(-2 * Real.pi * u * w) * Complex.I := by
    dsimp [sechBetaParameter]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero he, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, hp, Complex.exp_add, ← Complex.ofReal_exp, Complex.cpow_neg_one,
    Complex.real_smul]
  have hq : (2 * Real.exp (2 * u) : ℂ) * ↑(Real.exp (-u)) *
      (1 + (Real.exp (2 * u) : ℂ))⁻¹ = (Real.cosh u : ℂ)⁻¹ := by
    have hexp : Real.exp (2 * u) * Real.exp (-u) = Real.exp u := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hreal : 2 * Real.exp (2 * u) * Real.exp (-u) /
        (1 + Real.exp (2 * u)) = (Real.cosh u)⁻¹ := by
      rw [mul_assoc, hexp]
      exact sech_exp_quotient u
    calc
      _ = ((2 * Real.exp (2 * u) * Real.exp (-u) /
          (1 + Real.exp (2 * u)) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hreal, Complex.ofReal_inv]

  calc
    _ = Complex.exp (↑(-2 * Real.pi * u * w) * Complex.I) *
        ((2 * Real.exp (2 * u) : ℂ) * ↑(Real.exp (-u)) *
          (1 + (Real.exp (2 * u) : ℂ))⁻¹) := by push_cast; ring
    _ = _ := by rw [hq]

lemma sech_beta_gamma (w : ℝ) :
    Complex.Gamma (sechBetaParameter w) * Complex.Gamma (1 - sechBetaParameter w) =
      ((Real.pi / Real.cosh (Real.pi ^ 2 * w) : ℝ) : ℂ) := by
  rw [Complex.Gamma_mul_Gamma_one_sub]
  have hs : (Real.pi : ℂ) * sechBetaParameter w =
      (Real.pi : ℂ) / 2 - ((Real.pi ^ 2 * w : ℝ) : ℂ) * Complex.I := by
    dsimp [sechBetaParameter]
    push_cast
    ring
  rw [hs, Complex.sin_pi_div_two_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  push_cast
  rfl

end
end Erdos287.KuznetsovRadial
