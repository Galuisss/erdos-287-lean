import Erdos287.BesselConnection.Connection

/-! The actual two-branch Gamma expansion of the genuine K integral at small positive argument. -/

namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform BesselSeries

/-- The convergent two-branch Frobenius expansion, with the true native Gamma coefficients. -/
theorem K_eq_gamma_expansion {ν : ℂ} (hν : ν ∈ orderStrip)
    (hSin : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    K ν x = Complex.Gamma ν / 2 * ((x : ℂ) / 2) ^ (-ν) *
        (1 + remainder (((x : ℂ) / 2) ^ 2) (-ν)) +
      Complex.Gamma (-ν) / 2 * ((x : ℂ) / 2) ^ ν *
        (1 + remainder (((x : ℂ) / 2) ^ 2) ν) := by
  have hΓm : Complex.Gamma (1 - ν) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.sub_re, Complex.one_re]; linarith [hν.2])
  have hΓp : Complex.Gamma (ν + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith [hν.1])
  have hcm : ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) /
      Complex.Gamma (1 - ν) = Complex.Gamma ν / 2 := by
    have hc : (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) =
        (Complex.Gamma ν * Complex.Gamma (1 - ν)) / 2 := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
      ring
    rw [hc]
    field_simp
  have hcp : ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) /
      Complex.Gamma (ν + 1) = -Complex.Gamma (-ν) / 2 := by
    have hc : (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) =
        -(Complex.Gamma (-ν) * Complex.Gamma (ν + 1)) / 2 := by
      have hr := Complex.Gamma_mul_Gamma_one_sub (-ν)
      simp only [sub_neg_eq_add, add_comm 1 ν, mul_neg, Complex.sin_neg, div_neg] at hr
      rw [hr]
      ring
    rw [hc]
    field_simp
  rw [K_eq_I_connection hν hSin hx hx',
    I_eq_prefactor_mul_remainder (z := -ν) (by simp only [Complex.neg_re]; linarith [hν.2]),
    I_eq_prefactor_mul_remainder (z := ν) hν.1.le]
  simp only [neg_add_eq_sub]
  calc
    _ = (((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) / Complex.Gamma (1 - ν)) *
        ((x : ℂ) / 2) ^ (-ν) * (1 + remainder (((x : ℂ) / 2) ^ 2) (-ν)) -
      (((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) / Complex.Gamma (ν + 1)) *
        ((x : ℂ) / 2) ^ ν * (1 + remainder (((x : ℂ) / 2) ^ 2) ν) := by ring
    _ = _ := by rw [hcm, hcp]; ring

end
end Erdos287.BesselConnection
