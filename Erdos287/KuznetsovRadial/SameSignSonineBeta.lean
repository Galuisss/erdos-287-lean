module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic

/-! Exact integer Beta moments for the radial Sonine convolution. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

theorem integral_pow_one_sub_pow_complex (j k : ℕ) :
    (∫ t : ℝ in 0..1, (t : ℂ) ^ j * (1 - (t : ℂ)) ^ k) =
      (j.factorial : ℂ) * (k.factorial : ℂ) / ((j + k + 1).factorial : ℂ) := by
  have hj : 0 < Complex.re ((j : ℂ) + 1) := by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hk : 0 < Complex.re ((k : ℂ) + 1) := by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hh := Complex.Gamma_mul_Gamma_eq_betaIntegral hj hk
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (j : ℂ) + 1 + ((k : ℂ) + 1) = ((j + k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at hh
  have he : Complex.betaIntegral ((j : ℂ) + 1) ((k : ℂ) + 1) =
      ∫ t : ℝ in 0..1, (t : ℂ) ^ j * (1 - (t : ℂ)) ^ k := by
    simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast]
  rw [he] at hh
  exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (j + k + 1))).mpr
    (by simpa only [mul_comm] using hh.symm)

end

end Erdos287.KuznetsovRadial
