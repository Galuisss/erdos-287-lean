import Erdos287.BesselTransform.KFrequencyBase

/-! A genuine Gaussian bound for K₀ at every positive physical argument. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma realK_zero_gaussian_upper {x : ℝ} (hx : 0 < x) :
    SpectralKernel.K 0 x ≤ 4 / Real.sqrt x := by
  have hi : SpectralKernel.K 0 x ≤
      ∫ v in Ici (0 : ℝ), Real.exp (-(x / 8) * v ^ 2) := by
    apply integral_mono_ae (SpectralKernel.integrable_integrand 0 hx)
      (integrable_exp_neg_mul_sq (by positivity : 0 < x / 8)).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    simpa only [mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_div, Real.exp_zero, one_mul] using
      SpectralKernel.integrand_le_gaussian (0 : ℝ) hx (show 0 ≤ v from hv)
  rw [integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi] at hi
  have hπ : Real.sqrt (8 * Real.pi) ≤ 8 := by
    have hh := Real.sqrt_le_sqrt (show 8 * Real.pi ≤ (64 : ℝ) by linarith [Real.pi_lt_four])
    norm_num at hh ⊢
    exact hh
  apply hi.trans
  calc
    Real.sqrt (Real.pi / (x / 8)) / 2 = (Real.sqrt (8 * Real.pi) / 2) / Real.sqrt x := by
      rw [show Real.pi / (x / 8) = (8 * Real.pi) / x by ring, Real.sqrt_div (by positivity)]
      ring
    _ ≤ 4 / Real.sqrt x := div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)

lemma norm_K_imag_global_argument {x y : ℝ} (hx : 0 < x) :
    ‖K ((y : ℂ) * Complex.I) x‖ ≤ 4 / Real.sqrt x := by
  have hK := norm_K_le_realK ((y : ℂ) * Complex.I) hx
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero] at hK
  exact hK.trans (realK_zero_gaussian_upper hx)

end
end Erdos287.BesselTransform
