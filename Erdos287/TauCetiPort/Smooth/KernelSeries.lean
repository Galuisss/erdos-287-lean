import Erdos287.TauCetiPort.Smooth.KernelSmooth
import Erdos287.MaassPoincare.Fourier

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set Filter MaassPoincare
open scoped ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

lemma fourierKernelIntegrand_eq (ρ : ℤ → ℂ) (r : ℝ) (n : ℤ) (v : ℝ) (z : ℂ) :
    fourierKernelIntegrand ρ r (n, v) z = (ρ n * phase n z.re) *
      (SpectralKernel.integrand r (2 * Real.pi * (n.natAbs : ℝ) * z.im) v : ℂ) := by
  have hp : (((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ) := by push_cast; ring
  have hr : -((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im : ℝ) : ℂ) =
      ((-(2 * Real.pi * (n.natAbs : ℝ) * z.im) * Real.cosh v : ℝ) : ℂ) := by
    push_cast
    ring
  change (ρ n * (Real.cosh (r * v) : ℂ)) * Complex.exp (decayPhase n v z) = _
  rw [decayPhase_apply, sub_eq_add_neg, Complex.exp_add, hp, hr, ← Complex.ofReal_exp]
  simp only [phase, SpectralKernel.integrand, Complex.ofReal_mul]
  ring

lemma integral_fourierKernelIntegrand (ρ : ℤ → ℂ) (r : ℝ) (n : ℤ) (z : ℂ) :
    (∫ v in Ici (0 : ℝ), fourierKernelIntegrand ρ r (n, v) z) =
      ρ n * (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) * phase n z.re := by
  simp_rw [fourierKernelIntegrand_eq]
  rw [integral_const_mul]
  have he : (∫ v in Ici (0 : ℝ),
      (SpectralKernel.integrand r (2 * Real.pi * (n.natAbs : ℝ) * z.im) v : ℂ)) =
      (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) := by
    exact integral_complex_ofReal
  calc
    _ = (ρ n * phase n z.re) *
        (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) :=
      congrArg (fun w : ℂ => (ρ n * phase n z.re) * w) he
    _ = _ := by ring

/-- Fubini identifies the smooth kernel integral with the actual integer Fourier--K series. -/
theorem fourierKIntegral_eq_tsum {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    fourierKIntegral ρ r z = ∑' n : ℤ,
      ρ n * (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * z.im) : ℂ) * phase n z.re := by
  have hi := fourierKernelIntegrand_integrable hC hρ hρ0 r hz
  rw [fourierKIntegral, integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp only [count_real_singleton, one_smul, integral_fourierKernelIntegrand]

/-- Absolute convergence of the full Fourier--K series on every positive-height horocycle. -/
theorem summable_fourierK_modes {ρ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ n, ‖ρ n‖ ≤ C * (1 + (n.natAbs : ℝ))) (hρ0 : ρ 0 = 0)
    (r : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℤ => ‖ρ n *
      (SpectralKernel.K r (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ)‖) := by
  have hi := (fourierKernelIntegrand_integrable hC hρ hρ0 r
    (z := (⟨0, y⟩ : ℂ)) hy).integral_prod_left
  rw [integrable_count_iff] at hi
  simpa only [integral_fourierKernelIntegrand, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hi

end

end Erdos287.TauCetiPort.Smooth
