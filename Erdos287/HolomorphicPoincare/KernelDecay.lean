module

public import Erdos287.HolomorphicPoincare.InverseHeightIntegral
public import Erdos287.HolomorphicPoincare.WeightTwoBound
public import Erdos287.MaassPoincare.ExplicitKernel
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A square-root frequency bound for the actual weight-two Petersson kernel. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma norm_geometricKernel_two_exact (n : ℕ) (m : ℤ) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) (t : ℝ) :
    ‖geometricKernel 1 n m c hc.ne' hy t‖ =
      (c ^ 2 * (t ^ 2 + y ^ 2))⁻¹ *
        Real.exp (-(2 * Real.pi * n * y) / (c ^ 2 * (t ^ 2 + y ^ 2))) := by
  simp only [geometricKernel, norm_mul, norm_phase, mul_one, norm_seed,
    zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc]
  rw [mul_pow, norm_horocycle_sq, scaledInversion_horocycle_im]
  rw [mul_comm]
  congr 1
  ring

theorem norm_integral_geometricKernel_two_le_sqrt {n : ℕ} (hn : 0 < n) (m : ℤ)
    {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ‖∫ t : ℝ, geometricKernel 1 n m c hc.ne' hy t‖ ≤
      4 / (c * Real.sqrt (2 * Real.pi * n) * Real.sqrt y) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let η : ℝ := 2 * Real.pi * n / (c ^ 2 * y)
  have hη : 0 < η := by dsimp [η]; positivity
  have he (t : ℝ) : ‖geometricKernel 1 n m c hc.ne' hy t‖ =
      (1 / (c ^ 2 * y ^ 2)) * inverseHeightProfile η (y⁻¹ * t) := by
    rw [norm_geometricKernel_two_exact n m hc hy]
    have hQ : 1 + (y⁻¹ * t) ^ 2 = (t ^ 2 + y ^ 2) / y ^ 2 := by field_simp; ring
    unfold inverseHeightProfile
    rw [hQ]
    have hE : -η / ((t ^ 2 + y ^ 2) / y ^ 2) =
        -(2 * Real.pi * n * y) / (c ^ 2 * (t ^ 2 + y ^ 2)) := by
      dsimp only [η]
      field_simp
    rw [hE]
    field_simp
  have hmass : (∫ t : ℝ, ‖geometricKernel 1 n m c hc.ne' hy t‖) =
      (1 / (c ^ 2 * y)) * ∫ t : ℝ, inverseHeightProfile η t := by
    rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_const_mul,
      Measure.integral_comp_mul_left]
    simp only [inv_inv, smul_eq_mul, abs_of_pos hy]
    field_simp
  have hsqrt : Real.sqrt η = Real.sqrt (2 * Real.pi * n) / (c * Real.sqrt y) := by
    dsimp only [η]
    rw [Real.sqrt_div, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    positivity
  apply (norm_integral_le_integral_norm _).trans
  rw [hmass]
  have hh := mul_le_mul_of_nonneg_left (integral_inverseHeightProfile_le hη)
    (by positivity : 0 ≤ 1 / (c ^ 2 * y))
  convert hh using 1
  rw [hsqrt]
  field_simp
  rw [Real.sq_sqrt hy.le]

/-- The genuine J-kernel has square-root rather than linear frequency growth. -/
theorem norm_traceKernel_two_le_sqrt {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {c : ℝ} (hc : 0 < c) :
    ‖traceKernel 2 n m c‖ ≤ 4 * Real.exp (2 * Real.pi) * Real.sqrt m / c := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hmR
  have hmI : (0 : ℤ) < m := by exact_mod_cast hm
  have hi := integral_geometricKernel_eq_traceKernel (w := 1) (by decide) hn hmI hc hy
  simp only [Nat.reduceMul, Int.cast_natCast] at hi
  have hb := norm_integral_geometricKernel_two_le_sqrt hn (m : ℤ) hc hy
  rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ : 1 ≤ 2 * Real.pi * n := by nlinarith [Real.pi_gt_three]
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hπ
  have hb' : ‖traceKernel 2 n m c‖ * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹) ≤
      4 * Real.sqrt m / c := by
    apply hb.trans
    have hh : 4 / (c * Real.sqrt (2 * Real.pi * n) * Real.sqrt ((m : ℝ)⁻¹)) ≤
        4 / (c * Real.sqrt ((m : ℝ)⁻¹)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc.le)
          (Real.sqrt_nonneg ((m : ℝ)⁻¹))
    apply hh.trans_eq
    rw [Real.sqrt_inv]
    field_simp
  have hcancel : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹) = 1 := by
    rw [← Real.exp_add]
    have he : 2 * Real.pi + -2 * Real.pi * m * (m : ℝ)⁻¹ = 0 := by field_simp; ring
    rw [he, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left hb' (Real.exp_pos (2 * Real.pi)).le
  have he : Real.exp (2 * Real.pi) *
      (‖traceKernel 2 n m c‖ * Real.exp (-2 * Real.pi * m * (m : ℝ)⁻¹)) =
        ‖traceKernel 2 n m c‖ := by rw [mul_left_comm, hcancel, mul_one]
  rw [he] at hh
  convert hh using 1 <;> ring

end

end Erdos287.HolomorphicPoincare
