import Erdos287.BesselSeries.GlobalOrderBounds

namespace Erdos287.BesselTransform

noncomputable section

open BesselSeries KuznetsovRadial Set
open scoped Topology

theorem norm_diCoefficient_mul_nativeJ_all_argument {x t : ℝ} (hx : 0 < x) {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t * Complex.besselJ z x‖ ≤ 2 * Real.exp (x ^ 2 / 4) := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hR : ‖1 + R x z‖ ≤ Real.exp (x ^ 2 / 4) := by
    have hh := BesselConnection.norm_remainder_le_exp_sub_one (ν := z)
      (by rw [hz]) (-((x : ℂ) / 2) ^ 2)
    rw [norm_neg, norm_square_argument hx.le] at hh
    have hh' := (norm_add_le (1 : ℂ) (R x z)).trans (add_le_add le_rfl hh)
    norm_num only [norm_one] at hh'
    linarith only [hh']
  have he : diCoefficient t * Complex.besselJ z x =
      (diCoefficient t / Complex.Gamma (z + 1)) * ((x : ℂ) / 2) ^ z * (1 + R x z) := by
    rw [besselJ_eq_orderJ (by rw [hz]; norm_num)]
    unfold orderJ
    ring
  rw [he, norm_mul, norm_mul, hp, mul_one]
  exact mul_le_mul (norm_diCoefficient_div_Gamma_le_two ht hz hzi) hR (norm_nonneg _) (by norm_num)

theorem norm_sameSignKernel_largeFrequency_all_argument {x t : ℝ}
    (hx : 0 < x) (ht : 1 ≤ |t|) :
    ‖sameSignKernel t x‖ ≤ 4 * Real.exp (x ^ 2 / 4) := by
  have ht0 : t ≠ 0 := by intro he; simp only [he, abs_zero] at ht; linarith
  have hp := norm_diCoefficient_mul_nativeJ_all_argument hx (z := 2 * Complex.I * (t : ℂ)) ht
    (by simp [Complex.mul_re]) (by simp [Complex.mul_im, abs_mul])
  have hm := norm_diCoefficient_mul_nativeJ_all_argument hx (z := -2 * Complex.I * (t : ℂ)) ht
    (by simp [Complex.mul_re]) (by simp [Complex.mul_im, abs_mul])
  rw [sameSignKernel_eq_diCoefficient t x ht0, mul_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

theorem norm_besselJ_imag_difference_all_argument {x t : ℝ} (hx : 0 < x) (ht : |t| ≤ 1) :
    ‖Complex.besselJ (((2 * t : ℝ) : ℂ) * Complex.I) x -
      Complex.besselJ (((-2 * t : ℝ) : ℂ) * Complex.I) x‖ ≤
      4 * |t| * imaginaryOrderDerivativeBudget x := by
  have hminus : (((-2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have hplus : (((2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have hd (z : ℂ) (hz : z ∈ smallOrderStrip) :
      HasDerivAt (fun ν : ℂ ↦ Complex.besselJ ν x) (orderJDeriv x z) z :=
    hasDerivAt_nativeJ_order_strip_all_argument hx (by rw [hz.1]; norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℂ ↦ Complex.besselJ z x) (C := imaginaryOrderDerivativeBudget x) (s := smallOrderStrip)
    (fun z hz ↦ (hd z hz).differentiableAt)
    (fun z hz ↦ by rw [(hd z hz).deriv]; exact norm_orderJDeriv_all_argument hx hz.1 (abs_le.mpr hz.2))
    convex_smallOrderStrip hminus hplus
  have he : (((2 * t : ℝ) : ℂ) * Complex.I) - (((-2 * t : ℝ) : ℂ) * Complex.I) =
      (4 : ℂ) * (t : ℂ) * Complex.I := by push_cast; ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at h
  nlinarith only [h]

theorem norm_sameSignKernel_smallFrequency_all_argument {x t : ℝ}
    (hx : 0 < x) (ht : |t| ≤ 1) :
    ‖sameSignKernel t x‖ ≤ 2 * imaginaryOrderDerivativeBudget x := by
  by_cases ht0 : t = 0
  · subst t
    simp only [sameSignKernel, Complex.ofReal_zero, ite_true, norm_mul]
    norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hd := norm_orderJDeriv_all_argument hx (z := 0) (by simp) (by simp)
    rw [← (hasDerivAt_nativeJ_order_strip_all_argument hx (z := 0) (by norm_num)).deriv] at hd
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hJ := norm_besselJ_imag_difference_all_argument hx ht
  have hord₁ : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hord₂ : -2 * Complex.I * (t : ℂ) = ((-2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [sameSignKernel_eq_diCoefficient t x ht0, hord₁, hord₂, norm_mul]
  have hcoef := mul_le_mul_of_nonneg_right (norm_diCoefficient_mul_frequency_le_half ht0)
    (imaginaryOrderDerivativeBudget_nonneg x)
  have hh := mul_le_mul_of_nonneg_left hJ (norm_nonneg (diCoefficient t))
  nlinarith only [hcoef, hh]

theorem norm_sameSignKernel_all_argument {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖sameSignKernel t x‖ ≤ 2 * imaginaryOrderDerivativeBudget x + 4 * Real.exp (x ^ 2 / 4) := by
  rcases le_total |t| 1 with ht | ht
  · exact (norm_sameSignKernel_smallFrequency_all_argument hx ht).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (norm_sameSignKernel_largeFrequency_all_argument hx ht).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (imaginaryOrderDerivativeBudget_nonneg x)))

def sameSignKernelSlabBudget (a b : ℝ) : ℝ :=
  2 * (((|Real.log (a / 2)| + |Real.log (b / 2)|) * Real.exp 4 + 8 * Real.exp 8) *
    Real.exp (b ^ 2 / 4) + 2 * Real.exp 4 * Real.exp (b ^ 2)) + 4 * Real.exp (b ^ 2 / 4)

theorem sameSignKernelSlabBudget_nonneg (a b : ℝ) : 0 ≤ sameSignKernelSlabBudget a b := by
  unfold sameSignKernelSlabBudget
  positivity

theorem norm_sameSignKernel_slab {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) (t : ℝ) :
    ‖sameSignKernel t x‖ ≤ sameSignKernelSlabBudget a b := by
  have hx0 := ha.trans_le hx.1
  have hb0 := hx0.trans_le hx.2
  have hsq : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
  have hlo := Real.log_le_log (div_pos ha (by norm_num)) (div_le_div_of_nonneg_right hx.1 (by norm_num : (0 : ℝ) ≤ 2))
  have hhi := Real.log_le_log (div_pos hx0 (by norm_num)) (div_le_div_of_nonneg_right hx.2 (by norm_num : (0 : ℝ) ≤ 2))
  have hlog : |Real.log (x / 2)| ≤ |Real.log (a / 2)| + |Real.log (b / 2)| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log (a / 2)), abs_nonneg (Real.log (b / 2))]
    · linarith [le_abs_self (Real.log (b / 2)), abs_nonneg (Real.log (a / 2))]
  apply (norm_sameSignKernel_all_argument hx0 t).trans
  unfold imaginaryOrderDerivativeBudget sameSignKernelSlabBudget
  gcongr

end
end Erdos287.BesselTransform
