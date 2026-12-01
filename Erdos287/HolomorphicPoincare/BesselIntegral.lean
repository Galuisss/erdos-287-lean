module

public import Erdos287.HolomorphicPoincare.ExponentialKernel
public import Erdos287.HolomorphicPoincare.NativeBessel

/-! The actual horizontal holomorphic integral equals the native J-Bessel kernel, including weight two. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

theorem integral_exponential_reciprocal_eq_besselSeries {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    (∫ t : ℝ, Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
        Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
      ((-2 * Real.pi * Complex.I) ^ k * (m : ℂ) ^ (k - 1) *
        Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m)) *
          besselSeries (k - 1) (a * (-2 * Real.pi * Complex.I) * m) := by
  rw [integral_exponential_reciprocal_kernel hk a hy hm, besselSeries, ← tsum_mul_left]
  apply tsum_congr
  intro j
  have hindex : k + j - 1 = k - 1 + j := by omega
  rw [hindex]
  simp only [pow_add, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact J-Bessel evaluation of the horizontal holomorphic Bruhat kernel for every weight at
least two. All convergence and Fourier-inversion inputs have been paid. -/
theorem integral_exponential_reciprocal_besselJ (r : ℕ) {n m c y : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hy : 0 < y) :
    (∫ t : ℝ,
      Complex.exp (((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) /
        (horocyclePoint t y hy : ℂ)) *
        (horocyclePoint t y hy : ℂ) ^ (-((r + 2 : ℕ) : ℤ)) *
          Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) =
      (((-2 * Real.pi * Complex.I) ^ (r + 2) * (m : ℂ) ^ (r + 1)) /
        ((2 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ) ^ (r + 1)) *
          Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m) *
            Complex.besselJ (r + 1 : ℕ) (2 * ((2 * Real.pi * Real.sqrt (n * m) / c : ℝ) : ℂ)) := by
  let z : ℝ := 2 * Real.pi * Real.sqrt (n * m) / c
  have hz : 0 < z := by dsimp only [z]; positivity
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hroot : (Real.sqrt (n * m) : ℂ) ^ 2 = (n : ℂ) * m := by
    exact_mod_cast Real.sq_sqrt (mul_pos hn hm).le
  have ha : ((-2 * Real.pi * Complex.I * n) / (c : ℂ) ^ 2) *
      (-2 * Real.pi * Complex.I) * m = -(z : ℂ) ^ 2 := by
    dsimp only [z]
    push_cast
    field_simp
    simp only [mul_pow, Complex.I_sq]
    rw [hroot]
    ring
  have hB : besselSeries (r + 1) (-(z : ℂ) ^ 2) =
      Complex.besselJ (r + 1 : ℕ) (2 * (z : ℂ)) / (z : ℂ) ^ (r + 1) := by
    apply (eq_div_iff (pow_ne_zero _ hzC)).mpr
    simpa only [mul_comm] using (besselJ_nat_eq_series (r + 1) (z : ℂ)).symm
  rw [integral_exponential_reciprocal_eq_besselSeries (by omega : 2 ≤ r + 2) _ hy hm]
  rw [show r + 2 - 1 = r + 1 by omega, ha, hB]
  change _ = (((-2 * Real.pi * Complex.I) ^ (r + 2) * (m : ℂ) ^ (r + 1)) /
    (z : ℂ) ^ (r + 1)) * Complex.exp (-((2 * Real.pi * y : ℝ) : ℂ) * m) *
      Complex.besselJ (r + 1 : ℕ) (2 * (z : ℂ))
  ring

end

end Erdos287.HolomorphicPoincare
