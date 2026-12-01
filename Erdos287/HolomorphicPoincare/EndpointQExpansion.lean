import Erdos287.HolomorphicPoincare.EndpointFourier
import Erdos287.HolomorphicPoincare.EndpointInfinity

/-! The native q-expansion of the actual holomorphic weight-two endpoint. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped Real

lemma weightTwoFunction_periodic {N n : ℕ} (hn : 0 < n) :
    Function.Periodic (weightTwoFunction N n ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex
    (weightTwoSlashInvariantForm (N := N) hn) (one_mem_strictPeriods N)

lemma qExpansion_endpoint_coeff_fourier {N n : ℕ} (hn : 0 < n) (m : ℕ)
    {y : ℝ} (hy : 0 < y) :
    (qExpansion 1 (weightTwoFunction N n)).coeff m =
      (Real.exp (2 * Real.pi * m * y) : ℂ) *
        fourierCoefficient (weightTwoFunction N n) m hy := by
  have hh := qExpansion_coeff_eq_exp_mul_fourierCoeffOn zero_lt_one
    (weightTwoFunction_periodic (N := N) hn) (weightTwoFunction_mdifferentiable hn)
    (weightTwoFunction_isZeroAtImInfty hn).isBoundedAtImInfty hy m
  rw [fourierCoeffOn_eq_integral] at hh
  simp only [div_one, sub_zero, one_div_one, one_smul, smul_eq_mul,
    fourier_coe_apply, Complex.ofReal_one] at hh
  rw [hh, fourierCoefficient]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  have hp : (⟨(x : ℂ) + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane) =
      horocyclePoint x y hy := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [horocyclePoint]
  rw [hp]
  have he : Complex.exp (2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * x) =
      phase (-(m : ℤ)) x := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [he, mul_comm]

/-- The native q-expansion coefficients are exactly the convergent all-modulus `J₁` trace. -/
theorem qExpansion_endpoint_coeff {N n : ℕ} (hn : 0 < n) (m : ℕ) :
    (qExpansion 1 (weightTwoFunction N n)).coeff m = weightTwoCoefficient N n m := by
  rw [qExpansion_endpoint_coeff_fourier hn m (by norm_num : (0 : ℝ) < 1)]
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero]
    rw [fourierCoefficient_weightTwoFunction_nonpositive hn 0
      (by norm_num : (0 : ℝ) < 1) le_rfl]
    simp [weightTwoCoefficient]
  · rw [fourierCoefficient_weightTwoFunction_bessel_trace hn (Nat.pos_of_ne_zero hm)]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
    simp

theorem hasSum_weightTwo_qExpansion {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    HasSum (fun m : ℕ => weightTwoCoefficient N n m * seed m z) (weightTwoFunction N n z) := by
  have hh := hasSum_qExpansion zero_lt_one (weightTwoFunction_periodic (N := N) hn)
    (weightTwoFunction_mdifferentiable hn) (weightTwoFunction_isZeroAtImInfty hn).isBoundedAtImInfty z
  simpa only [qExpansion_endpoint_coeff hn, smul_eq_mul, seed_eq_qParam_pow] using hh

end

end Erdos287.HolomorphicPoincare
