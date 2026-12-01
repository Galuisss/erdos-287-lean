module

public import Erdos287.HolomorphicPoincare.BesselTrace

/-! A uniform polynomial bound for the actual weight-two J-kernel, from its real-line integral. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma integral_inv_add_sq {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, (t ^ 2 + y ^ 2)⁻¹) = Real.pi / y := by
  have he (t : ℝ) : (t ^ 2 + y ^ 2)⁻¹ =
      (y ^ 2)⁻¹ * (1 + (y⁻¹ * t) ^ 2)⁻¹ := by field_simp; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_const_mul,
    integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hy)]
  field_simp

lemma norm_geometricKernel_two_le (n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖geometricKernel 1 n m c hc hy t‖ ≤ (c ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ := by
  have hh := norm_seed_le_one n (scaledInversion c hc • horocyclePoint t y hy)
  have hpow : ‖(horocyclePoint t y hy : ℂ)‖ ^ 2 = t ^ 2 + y ^ 2 := norm_horocycle_sq t hy
  simp only [geometricKernel, norm_mul, norm_phase, mul_one, zpow_neg, zpow_natCast,
    norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, sq_abs, hpow, mul_inv_rev]
  simpa only [mul_comm] using mul_le_of_le_one_left
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg c))
      (inv_nonneg.mpr (add_nonneg (sq_nonneg t) (sq_nonneg y)))) hh

lemma norm_integral_geometricKernel_two_le (n : ℕ) (m : ℤ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) :
    ‖∫ t : ℝ, geometricKernel 1 n m c hc hy t‖ ≤ Real.pi / (c ^ 2 * y) := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ t : ℝ, (c ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ :=
      integral_mono (geometricKernel_integrable (by decide : 1 ≤ 1) n m c hc hy).norm
        ((integrable_inv_add_sq hy).const_mul _)
        (norm_geometricKernel_two_le n m c hc hy)
    _ = _ := by rw [integral_const_mul, integral_inv_add_sq hy]; ring

/-- A polynomial frequency bound, uniform in the seed frequency and in every positive modulus. -/
theorem norm_traceKernel_two_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ‖traceKernel 2 n m c‖ ≤ Real.pi * Real.exp (2 * Real.pi) * m / c ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hmR
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hi := integral_geometricKernel_eq_traceKernel (w := 1) (by decide) hn hmI hc hy
  simp only [Nat.reduceMul, Int.cast_natCast] at hi
  have hb := norm_integral_geometricKernel_two_le n m c hc.ne' hy
  rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have he : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹) = 1 := by
    rw [← Real.exp_add]
    have hz : 2 * Real.pi + -2 * Real.pi * m * (m : ℝ)⁻¹ = 0 := by field_simp; ring
    rw [hz, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left hb (Real.exp_pos (2 * Real.pi)).le
  have hl : Real.exp (2 * Real.pi) *
      (‖traceKernel 2 n m c‖ * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹)) =
        ‖traceKernel 2 n m c‖ := by rw [mul_left_comm, he, mul_one]
  rw [hl] at hh
  convert hh using 1
  field_simp

end

end Erdos287.HolomorphicPoincare
