import Erdos287.BesselTransform.GammaNorm

/-! Quantitative Gamma factors for the small and large real-frequency ranges. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder
open scoped Topology

lemma norm_Gamma_one_add_imag_neg (y : ℝ) :
    ‖Complex.Gamma (1 + (-y : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
  have h : 1 + (-y : ℂ) * Complex.I = starRingEnd ℂ (1 + (y : ℂ) * Complex.I) := by
    simp
  rw [h, Complex.Gamma_conj, Complex.norm_conj]

lemma norm_Gamma_one_add_imag_abs (y : ℝ) :
    ‖Complex.Gamma (1 + ((|y| : ℝ) : ℂ) * Complex.I)‖ =
      ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, Complex.ofReal_neg, norm_Gamma_one_add_imag_neg]

/-- The inverse Gamma factor is uniformly bounded for the entire small-frequency path. -/
theorem inv_norm_Gamma_one_add_imag_le_exp_four {y : ℝ} (hy : |y| ≤ 2) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp 4 := by
  have h := exp_neg_le_norm_Gamma_one_add_imag_sq (abs_nonneg y)
  rw [norm_Gamma_one_add_imag_abs] at h
  have he : Real.exp (-8) ≤ Real.exp (-Real.pi * |y|) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_lt_four, abs_nonneg y])
  have hs : Real.exp (-8) = Real.exp (-4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hn : Real.exp (-4) ≤ ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
    rw [hs] at he
    nlinarith [norm_nonneg (Complex.Gamma (1 + (y : ℂ) * Complex.I)), Real.exp_pos (-4)]
  have hi := one_div_le_one_div_of_le (Real.exp_pos (-4)) hn
  simpa only [one_div, Real.exp_neg, inv_inv] using hi

/-- The real magnitude of the Gamma coefficient in the J part of DI (1.22). -/
def gammaFactorNorm (t : ℝ) : ℝ :=
  Real.pi / (2 * Real.sinh (Real.pi * t) *
    ‖Complex.Gamma (1 + ((2 * t : ℝ) : ℂ) * Complex.I)‖)

lemma gammaFactorNorm_sq {t : ℝ} (ht : 0 < t) :
    gammaFactorNorm t ^ 2 = Real.pi / (4 * t) *
      (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t)) := by
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  unfold gammaFactorNorm
  rw [div_pow, mul_pow, mul_pow, norm_Gamma_one_add_imag_sq (by positivity : 2 * t ≠ 0),
    show Real.pi * (2 * t) = 2 * (Real.pi * t) by ring, Real.sinh_two_mul]
  field_simp [hs.ne', hc.ne', ht.ne']
  ring

lemma cosh_le_two_mul_sinh {t : ℝ} (ht : 1 ≤ t) :
    Real.cosh (Real.pi * t) ≤ 2 * Real.sinh (Real.pi * t) := by
  have hv : 1 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
  have he : (3 : ℝ) ≤ Real.exp (Real.pi * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    nlinarith [Real.add_one_le_exp (2 * (Real.pi * t))]
  have he' : 3 / Real.exp (Real.pi * t) ≤ Real.exp (Real.pi * t) :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith)
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  simp only [div_eq_mul_inv] at he'
  nlinarith

/-- Reflection cancels the exponential Gamma growth in the exact DI prefactor. -/
theorem gammaFactorNorm_le_two {t : ℝ} (ht : 1 ≤ t) : gammaFactorNorm t ≤ 2 := by
  have htp : 0 < t := by linarith
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have h₁ : Real.pi / (4 * t) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_lt_four])
  have h₂ : Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) ≤ 2 :=
    (div_le_iff₀ hs).mpr (cosh_le_two_mul_sinh ht)
  have h : gammaFactorNorm t ^ 2 ≤ 2 := by
    rw [gammaFactorNorm_sq htp]
    calc
      _ ≤ (1 : ℝ) * 2 := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
      _ = 2 := by ring
  nlinarith

end
end Erdos287.BesselTransform
