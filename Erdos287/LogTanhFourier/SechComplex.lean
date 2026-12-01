module

public import Erdos287.LogTanhFourier.SechAlgebra

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

lemma sech_complex_beta_pullback (ν : ℂ) (u : ℝ) :
    (2 * Real.exp (2 * u)) •
        ((Real.exp (2 * u) : ℂ) ^ ((1 + ν) / 2 - 1) *
          (1 + (Real.exp (2 * u) : ℂ)) ^ (-1 : ℂ)) =
      Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ) := by
  have he : (Real.exp (2 * u) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_ne_zero (2 * u))
  have hp : ((2 * u : ℝ) : ℂ) * ((1 + ν) / 2 - 1) =
      ((-u : ℝ) : ℂ) + ν * (u : ℂ) := by push_cast; ring
  rw [Complex.cpow_def_of_ne_zero he, ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp, hp, Complex.exp_add, ← Complex.ofReal_exp, Complex.cpow_neg_one,
    Complex.real_smul]
  have hreal : 2 * Real.exp (2 * u) * Real.exp (-u) /
      (1 + Real.exp (2 * u)) = (Real.cosh u)⁻¹ := by
    rw [mul_assoc, ← Real.exp_add, show 2 * u + -u = u by ring]
    exact sech_exp_quotient u
  have hq : (2 * Real.exp (2 * u) : ℂ) * ↑(Real.exp (-u)) *
      (1 + (Real.exp (2 * u) : ℂ))⁻¹ = (Real.cosh u : ℂ)⁻¹ := by
    calc
      _ = ((2 * Real.exp (2 * u) * Real.exp (-u) /
          (1 + Real.exp (2 * u)) : ℝ) : ℂ) := by push_cast; ring
      _ = _ := by rw [hreal, Complex.ofReal_inv]
  calc
    _ = Complex.exp (ν * (u : ℂ)) *
        ((2 * Real.exp (2 * u) : ℂ) * ↑(Real.exp (-u)) *
          (1 + (Real.exp (2 * u) : ℂ))⁻¹) := by push_cast; ring
    _ = _ := by rw [hq, div_eq_mul_inv]

/-- The bilateral hyperbolic-secant transform on its full absolute-convergence strip. -/
theorem sech_complex_integral (ν : ℂ) (hν : |ν.re| < 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ)) ∧
      (∫ u : ℝ, Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ)) =
        (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * ν / 2) := by
  let s : ℂ := (1 + ν) / 2
  let G : ℝ → ℂ := fun y => (y : ℂ) ^ (s - 1) * (1 + (y : ℂ)) ^ (-1 : ℂ)
  let F : ℝ → ℂ := fun v => Real.exp v • G (Real.exp v)
  have hs : s.re = (1 + ν.re) / 2 := by simp [s, Complex.add_re]
  have hb := TauCetiPort.Beta.secondBeta (s := s) (a := 1)
    (by rw [hs]; have := (abs_lt.mp hν).1; linarith)
    (by rw [hs]; have := (abs_lt.mp hν).2; norm_num; linarith)
  have hi : Integrable F := (integrable_comp_exp G).mpr hb.1
  have hpoint (u : ℝ) : (2 : ℝ) • F (2 * u) =
      Complex.exp (ν * (u : ℂ)) / (Real.cosh u : ℂ) := by
    dsimp only [F, G, s]
    rw [smul_smul]
    exact sech_complex_beta_pullback ν u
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
      _ = Complex.Gamma s * Complex.Gamma (1 - s) := by
        simpa only [Complex.Gamma_one, div_one] using hb.2
      _ = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) :=
        Complex.Gamma_mul_Gamma_one_sub s
      _ = _ := by
        have hs' : (Real.pi : ℂ) * s =
            (Real.pi : ℂ) * ν / 2 + (Real.pi : ℂ) / 2 := by dsimp [s]; ring
        rw [hs', Complex.sin_add_pi_div_two]

end
end Erdos287.KuznetsovRadial
