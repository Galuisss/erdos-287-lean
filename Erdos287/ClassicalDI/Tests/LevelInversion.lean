import Erdos287.ClassicalDI.Tests.LevelFourier

/-! Exact angular Fourier inversion of the actual logarithmic modulus weight. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology FourierTransform

set_option backward.isDefEq.respectTransparency false

theorem levelFourierDensity_inversion (u : ℝ) :
    (∫ s : ℝ, levelFourierDensity s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))) = levelWeight u := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  let F : ℝ → ℂ := fun s => levelFourierDensity s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))
  have hs := congrArg (fun z : ℂ => (c : ℝ) • z) (Measure.integral_comp_mul_left F c)
  rw [abs_of_pos (inv_pos.mpr hc), smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hs
  have hpoint (t : ℝ) : (c : ℝ) • F (c * t) =
      Complex.exp ((((2 * Real.pi * (u * t) : ℝ) : ℂ)) * Complex.I) * (𝓕 levelWeight) t := by
    change (c : ℝ) • (((1 / c : ℝ) • (𝓕 levelWeight) ((c * t) / c)) *
      Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) * (u : ℂ))) = _
    rw [mul_div_cancel_left₀ t hc.ne', ← smul_mul_assoc, smul_smul, mul_one_div_cancel hc.ne', one_smul]
    have he : Complex.I * ((c * t : ℝ) : ℂ) * (u : ℂ) =
        (((2 * Real.pi * (u * t) : ℝ) : ℂ)) * Complex.I := by
      dsimp only [c]
      push_cast
      ring
    rw [he, mul_comm]
  have h := levelWeight_integrable.fourierInv_fourier_eq levelWeight_fourier_integrable
    (levelWeight_contDiff.continuous.continuousAt (x := u))
  simp only [Real.fourierInv_eq', RCLike.inner_apply, conj_trivial, smul_eq_mul] at h
  change (∫ s : ℝ, F s) = _
  rw [← hs, ← integral_smul]
  simpa only [hpoint] using h

end
end Erdos287.ClassicalDI.Tests
