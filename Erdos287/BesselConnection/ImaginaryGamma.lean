import Erdos287.BesselTransform.GammaNorm
import Erdos287.BesselConnection.ProbePhysical

/-! The exact imaginary Gamma norm and cancellation of the spectral hyperbolic weight. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform

/-- The Gamma norm on the imaginary order line, in its standard unshifted normalization. -/
theorem norm_Gamma_imag_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (t * Real.sinh (Real.pi * t)) := by
  have hν : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hs : Real.sinh (Real.pi * t) ≠ 0 :=
    mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero ht)
  have hn : ‖Complex.Gamma (1 + (t : ℂ) * Complex.I)‖ ^ 2 =
      t ^ 2 * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [add_comm 1, Complex.Gamma_add_one _ hν, norm_mul, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := norm_Gamma_one_add_imag_sq ht
  rw [hn] at h
  have he := (eq_div_iff hs).mp h
  apply (eq_div_iff (mul_ne_zero ht hs)).mpr
  apply mul_left_cancel₀ ht
  linear_combination he

/-- The spectral `cosh` factor cancels the Gamma exponential loss with only linear frequency cost. -/
theorem inv_one_add_le_cosh_mul_norm_Gamma_imag_sq {t : ℝ} (ht : 0 < t) :
    1 / (1 + t) ≤ Real.cosh (Real.pi * t) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 := by
  rw [norm_Gamma_imag_sq ht.ne', ← mul_div_assoc]
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : Real.sinh (Real.pi * t) ≤ Real.cosh (Real.pi * t) := by
    have h := Real.exp_pos (-(Real.pi * t))
    rw [← Real.cosh_sub_sinh] at h
    linarith
  have hp : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have ht' : t ≤ Real.pi * (1 + t) := by nlinarith
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + t) (mul_pos ht hs)).mpr
  have h1 := mul_le_mul_of_nonneg_left hc ht.le
  have h2 := mul_le_mul_of_nonneg_right ht' (Real.cosh_pos (Real.pi * t)).le
  nlinarith

end
end Erdos287.BesselConnection

namespace Erdos287.SpectralProbe

noncomputable section

/-- The genuine high-frequency probe retains the exact polynomial spectral normalization. -/
theorem highPhysicalAverage_weighted_sq_lower {t tstar : ℝ} (ht : 10 ≤ t)
    (hmatch : |tstar - t| ≤ 1 / 2) :
    (9 / 100 : ℝ) / (1 + t) ≤ Real.cosh (Real.pi * t) * ‖highPhysicalAverage t tstar‖ ^ 2 := by
  have h := highPhysicalAverage_lower ht hmatch
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 10 : ℝ) *
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖) h 2
  have hΓ := BesselConnection.inv_one_add_le_cosh_mul_norm_Gamma_imag_sq
    (by linarith : 0 < t)
  have h1 := mul_le_mul_of_nonneg_left hsq (Real.cosh_pos (Real.pi * t)).le
  have h2 := mul_le_mul_of_nonneg_left hΓ (by norm_num : (0 : ℝ) ≤ 9 / 100)
  calc
    _ = (9 / 100 : ℝ) * (1 / (1 + t)) := by ring
    _ ≤ (9 / 100 : ℝ) * (Real.cosh (Real.pi * t) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2) := h2
    _ = Real.cosh (Real.pi * t) * ((3 / 10 : ℝ) * ‖Complex.Gamma ((t : ℂ) * Complex.I)‖) ^ 2 := by ring
    _ ≤ _ := h1

end
end Erdos287.SpectralProbe
