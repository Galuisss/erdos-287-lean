import Erdos287.LogTanhFourier.Series

/-! The Fourier transform of the genuine full-line log-tanh Abel kernel. -/

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory FourierTransform
open scoped Topology FourierTransform

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

/-- Mathlib's Fourier convention is `exp (-2 * π * I * w * x)`. -/
theorem fourier_logTanhKernel {w : ℝ} (hw : w ≠ 0) :
    𝓕 (fun x : ℝ => (logTanhKernel x : ℂ)) w =
      ((-Real.tanh (Real.pi ^ 2 * w) / (2 * w) : ℝ) : ℂ) := by
  have ha : 2 * Real.pi * w ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hw
  rw [fourier_logTanhKernel_eq_tsum, tsum_oddResolvent ha,
    show Real.pi * (2 * Real.pi * w) / 2 = Real.pi ^ 2 * w by ring]
  exact_mod_cast (show -(4 * (Real.pi * Real.tanh (Real.pi ^ 2 * w) / (4 * (2 * Real.pi * w)))) =
      -Real.tanh (Real.pi ^ 2 * w) / (2 * w) by
    field_simp
    <;> ring)

/-- The integrable logarithmic singularity contributes the finite mass `-π²/2`. -/
theorem fourier_logTanhKernel_zero :
    𝓕 (fun x : ℝ => (logTanhKernel x : ℂ)) 0 = ((-Real.pi ^ 2 / 2 : ℝ) : ℂ) := by
  rw [fourier_logTanhKernel_eq_tsum]
  simp only [mul_zero, tsum_oddResolvent_zero]
  push_cast
  ring

theorem integral_logTanhKernel : (∫ x : ℝ, logTanhKernel x) = -Real.pi ^ 2 / 2 := by
  rw [integral_logTanhKernel_eq_tsum]
  have heq : (∑' n : ℕ, 4 / (2 * (n : ℝ) + 1) ^ 2) =
      4 * ∑' n : ℕ, oddResolvent 0 n := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp [oddResolvent, div_eq_mul_inv]
  rw [heq, tsum_oddResolvent_zero]
  ring

end
end Erdos287.KuznetsovRadial
