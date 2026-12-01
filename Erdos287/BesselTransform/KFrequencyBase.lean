import Erdos287.BesselTransform.KWholeIntegral
import Erdos287.BesselTransform.KExceptional

/-! Explicit cancellation of the DI `cosh(πt)` factor by the actual K contour shift. -/

namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set

/-- The concrete contour height used at real frequency `y ≥ 2`. -/
def kShiftAngle (y : ℝ) : ℝ := Real.pi / 2 - 1 / y

lemma kShiftAngle_bounds {y : ℝ} (hy : 2 ≤ y) :
    0 ≤ kShiftAngle y ∧ kShiftAngle y < Real.pi / 2 := by
  have hyp : 0 < y := by linarith
  have hi : 1 / y ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hy
  dsimp [kShiftAngle]
  constructor <;> linarith [Real.pi_gt_three, one_div_pos.mpr hyp]

lemma kShiftAngle_cos_lower {y : ℝ} (hy : 2 ≤ y) :
    1 / (2 * y) ≤ Real.cos (kShiftAngle y) := by
  have hyp : 0 < y := by linarith
  have hi : 1 / y ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hy
  rw [kShiftAngle, Real.cos_pi_div_two_sub]
  have hs := Real.mul_le_sin (show 0 ≤ 1 / y by positivity)
    (show 1 / y ≤ Real.pi / 2 by linarith [Real.pi_gt_three])
  have hπ : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
  have hm := mul_le_mul_of_nonneg_right hπ (show 0 ≤ 1 / y by positivity)
  have he : (1 / 2 : ℝ) * (1 / y) = 1 / (2 * y) := by ring
  rw [he] at hm
  exact hm.trans hs

lemma kShiftAngle_prefactor {y : ℝ} (hy : 2 ≤ y) :
    Real.cosh (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y) ≤ Real.exp 1 := by
  have hyp : 0 < y := by linarith
  calc
    _ ≤ Real.exp (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y) :=
      mul_le_mul_of_nonneg_right
        (SpectralKernel.cosh_le_exp_of_nonneg (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      unfold kShiftAngle
      field_simp
      ring

lemma realK_nonneg (r x : ℝ) : 0 ≤ SpectralKernel.K r x :=
  integral_nonneg (fun v ↦ SpectralKernel.integrand_nonneg r x v)

/-- The actual contour shift pays the full exponential spectral normalization. -/
theorem cosh_mul_norm_K_imag_upper {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hy : 2 ≤ y) :
    Real.cosh (Real.pi * y / 2) * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      Real.exp 1 * (Real.log (2 / x) + Real.log (2 * y) + 2) := by
  have hyp : 0 < y := by linarith
  have hδ := kShiftAngle_bounds hy
  have hc : 0 < Real.cos (kShiftAngle y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ.2⟩
  have ha : 0 < x * Real.cos (kShiftAngle y) := mul_pos hx hc
  have hasmall : x * Real.cos (kShiftAngle y) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hx.le).trans (by simpa using hx')
  have harg : x / (2 * y) ≤ x * Real.cos (kShiftAngle y) := by
    have hm := mul_le_mul_of_nonneg_left (kShiftAngle_cos_lower hy) hx.le
    simpa only [mul_one_div] using hm
  have hrecip : 2 / (x * Real.cos (kShiftAngle y)) ≤ (2 / x) * (2 * y) := by
    calc
      _ ≤ 2 / (x / (2 * y)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) harg
      _ = _ := by field_simp
  have hlog := Real.log_le_log (show 0 < 2 / (x * Real.cos (kShiftAngle y)) by positivity) hrecip
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hK := norm_K_imag_le_shift hx hyp.le hδ.1 hδ.2
  have hK₀ := realK_small_upper ha hasmall (r := 0) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, mul_one] at hK₀
  calc
    _ ≤ (Real.cosh (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y)) *
        SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) := by
      have h := mul_le_mul_of_nonneg_left hK (Real.cosh_pos (Real.pi * y / 2)).le
      nlinarith
    _ ≤ Real.exp 1 * SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) :=
      mul_le_mul_of_nonneg_right (kShiftAngle_prefactor hy) (realK_nonneg _ _)
    _ ≤ Real.exp 1 * (Real.log (2 / (x * Real.cos (kShiftAngle y))) + 2) :=
      mul_le_mul_of_nonneg_left hK₀ (Real.exp_pos _).le
    _ ≤ _ := by gcongr

lemma K_neg_order (ν : ℂ) (x : ℝ) : K (-ν) x = K ν x := by
  simp [K, kIntegrand, neg_mul, Complex.cosh_neg]

lemma K_imag_abs_order (y x : ℝ) :
    K (((|y| : ℝ) : ℂ) * Complex.I) x = K ((y : ℂ) * Complex.I) x := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, Complex.ofReal_neg, neg_mul, K_neg_order]

lemma norm_cosh_real_frequency (t : ℝ) :
    ‖Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.cosh (Real.pi * |t|) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos]

/-- A polynomial-loss pointwise kernel bound, before transferring six derivatives to the test. -/
theorem norm_oppositeSignKernel_largeFrequency_base {x t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel t x‖ ≤
      2 * Real.exp 1 * (Real.log (2 / x) + Real.log (4 * |t|) + 2) := by
  have hK := cosh_mul_norm_K_imag_upper hx hx' (y := 2 * |t|) (by linarith)
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hKa : K (2 * Complex.I * (t : ℂ)) x = K (((2 * |t| : ℝ) : ℂ) * Complex.I) x := by
    rw [he, ← K_imag_abs_order]
    congr 3
    simp [abs_mul]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hKa]
  have hc : Real.cosh (Real.pi * (2 * |t|) / 2) = Real.cosh (Real.pi * |t|) := by congr 1; ring
  rw [hc, show 2 * (2 * |t|) = 4 * |t| by ring] at hK
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖) := by
      have h := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖ by positivity)
      nlinarith
    _ ≤ _ := by nlinarith

/-- The only remaining real-frequency loss is quadratic, paid by six logarithmic derivatives. -/
theorem norm_oppositeSignKernel_largeFrequency_support_base {x Y t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel t x‖ ≤
      32 * Real.exp 1 * (1 + Real.log (2 * Y)) * |t| ^ 2 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hsq : 1 ≤ |t| ^ 2 := by nlinarith
  have hlogt := Real.log_le_sub_one_of_pos (show 0 < 4 * |t| by linarith)
  have hlogt' : Real.log (4 * |t|) ≤ 4 * |t| ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 12 * (1 + Real.log (2 * Y)) by positivity)
  have hsum : Real.log (2 / x) + Real.log (4 * |t|) + 2 ≤
      16 * (1 + Real.log (2 * Y)) * |t| ^ 2 := by
    have hpos := mul_nonneg hlog (sq_nonneg |t|)
    nlinarith
  calc
    _ ≤ 2 * Real.exp 1 * (Real.log (2 / x) + Real.log (4 * |t|) + 2) :=
      norm_oppositeSignKernel_largeFrequency_base hx hx' ht
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * Real.exp 1 by positivity)]

end
end Erdos287.BesselTransform
