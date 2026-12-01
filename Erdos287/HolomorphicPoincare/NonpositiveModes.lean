module

public import Erdos287.HolomorphicPoincare.ExponentialKernel
public import Mathlib.Topology.Piecewise

/-! Vanishing of every zero and negative Fourier mode of the genuine holomorphic real-line kernel. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare
open scoped FourierTransform Topology

lemma gammaProfile_continuous {j : ℕ} (hj : 1 ≤ j) (y : ℝ) :
    Continuous (gammaProfile j y) := by
  classical
  have hc : Continuous (laplaceIntegrand j (2 * Real.pi * y : ℝ)) := by
    unfold laplaceIntegrand
    fun_prop
  change Continuous ((Ioi (0 : ℝ)).piecewise
    (laplaceIntegrand j (2 * Real.pi * y : ℝ)) (fun _ => 0))
  apply Continuous.piecewise _ hc continuous_const
  intro t ht
  have ht0 : t = 0 := by simpa only [frontier_Ioi, mem_singleton_iff] using ht
  subst t
  simp [laplaceIntegrand, zero_pow (by omega : j ≠ 0)]

/-- The endpoint zero mode and all negative modes vanish by Fourier inversion of the actual
positive half-line Gamma profile. -/
theorem integral_reciprocalPower_nonpositive {k : ℕ} (hk : 2 ≤ k) {y m : ℝ}
    (hy : 0 < y) (hm : m ≤ 0) :
    (∫ t : ℝ, Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))) = 0 := by
  let C : ℂ := ((k - 1).factorial : ℂ) / (-2 * Real.pi * Complex.I) ^ k
  have hk₁ : k - 1 + 1 = k := by omega
  have hInv : 𝓕⁻ (gammaProfile (k - 1) y) = fun t : ℝ =>
      C * (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) := by
    funext t
    simpa only [hk₁, C] using gammaProfile_fourierInv (k - 1) hy t
  have hh : 𝓕 (𝓕⁻ (gammaProfile (k - 1) y)) m = gammaProfile (k - 1) y m :=
    (gammaProfile_integrable (k - 1) hy).fourier_fourierInv_eq
    (gammaProfile_fourier_integrable (by omega : 1 ≤ k - 1) hy)
    (gammaProfile_continuous (by omega : 1 ≤ k - 1) y).continuousAt
  rw [hInv, Real.fourier_real_eq_integral_exp_smul] at hh
  simp only [smul_eq_mul] at hh
  have he : (fun t : ℝ => Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
      (C * (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)))) = fun t : ℝ =>
        C * (Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
          (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ))) := by funext t; ring
  rw [he, integral_const_mul, gammaProfile,
    Set.indicator_of_notMem (show m ∉ Ioi (0 : ℝ) from not_lt.mpr hm)] at hh
  have hb : (-2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hC : C ≠ 0 := div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (k - 1))
    (pow_ne_zero _ hb)
  exact (mul_eq_zero.mp hh).resolve_left hC

theorem integral_exponential_reciprocal_nonpositive {k : ℕ} (hk : 2 ≤ k) (a : ℂ)
    {y m : ℝ} (hy : 0 < y) (hm : m ≤ 0) :
    (∫ t : ℝ, Complex.exp (a / (horocyclePoint t y hy : ℂ)) *
      (horocyclePoint t y hy : ℂ) ^ (-(k : ℤ)) *
        Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I)) = 0 := by
  simp_rw [← tsum_reciprocalExponentialTerm k a hy m]
  rw [← integral_tsum_of_summable_integral_norm
    (fun j => reciprocalExponentialTerm_integrable hk a hy m j)
    (summable_integral_norm_reciprocalExponentialTerm hk a hy m)]
  have hzero (j : ℕ) : (∫ t : ℝ, reciprocalExponentialTerm k a hy m j t) = 0 := by
    have he : reciprocalExponentialTerm k a hy m j = fun t : ℝ => (a ^ j / (j.factorial : ℂ)) *
        (Complex.exp ((-2 * Real.pi * t * m : ℝ) * Complex.I) *
          (horocyclePoint t y hy : ℂ) ^ (-((k + j : ℕ) : ℤ))) := by
      funext t
      unfold reciprocalExponentialTerm
      ring
    rw [he, integral_const_mul, integral_reciprocalPower_nonpositive (by omega : 2 ≤ k + j) hy hm,
      mul_zero]
  simp only [hzero, tsum_zero]

end

end Erdos287.HolomorphicPoincare
