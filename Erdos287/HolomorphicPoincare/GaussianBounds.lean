module

public import Erdos287.HolomorphicPoincare.GaussianKernel
public import Erdos287.HolomorphicPoincare.WeightTwoBound

/-! Uniform integrable value and derivative bounds for the actual Gaussian weight-two kernel. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Filter UpperHalfPlane MaassPoincare

lemma norm_line_reciprocal_le {k : ℕ} (hk : 2 ≤ k) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖linePoint y t ^ (-(k : ℤ))‖ ≤ (y ^ (k - 2))⁻¹ * (t ^ 2 + y ^ 2)⁻¹ := by
  have hn := Complex.im_le_norm (linePoint y t)
  have hz : 0 < ‖linePoint y t‖ := by
    apply hy.trans_le
    simpa only [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using hn
  have hn' : y ≤ ‖linePoint y t‖ := by
    simpa only [linePoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using hn
  have hsq : ‖linePoint y t‖ ^ 2 = t ^ 2 + y ^ 2 := by
    rw [linePoint_eq_horocycle hy]
    exact norm_horocycle_sq t hy
  have hp : ‖linePoint y t‖ ^ k = ‖linePoint y t‖ ^ (k - 2) * ‖linePoint y t‖ ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hh := one_div_le_one_div_of_le (by positivity : 0 < y ^ (k - 2) * ‖linePoint y t‖ ^ 2)
    (show y ^ (k - 2) * ‖linePoint y t‖ ^ 2 ≤ ‖linePoint y t‖ ^ k by
      rw [hp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hn' _) (sq_nonneg _))
  simpa only [zpow_neg, zpow_natCast, norm_inv, norm_pow, one_div, mul_inv_rev, hsq, mul_comm] using hh

lemma norm_line_reciprocal_two {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖linePoint y t ^ (-(2 : ℤ))‖ = (t ^ 2 + y ^ 2)⁻¹ := by
  rw [zpow_neg, zpow_ofNat, norm_inv, norm_pow, linePoint_eq_horocycle hy,
    norm_horocycle_sq]

lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hh := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  exact hh

lemma gaussian_slope_bound {α y : ℝ} (hα : 0 ≤ α) (hy : 0 < y) (t : ℝ) :
    2 * α * |t| * Real.exp (-α * (t ^ 2 + y ^ 2)) ≤ 1 / y := by
  have ht : 2 * y * |t| ≤ t ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|t| - y), sq_abs t]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hα)
    (Real.exp_pos (-α * (t ^ 2 + y ^ 2))).le
  have he := mul_exp_neg_le_one (α * (t ^ 2 + y ^ 2))
  rw [← neg_mul] at he
  apply (le_div_iff₀ hy).mpr
  nlinarith

lemma norm_gaussianLineKernel_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) (t : ℝ) :
    ‖gaussianLineKernel n c ε y t‖ ≤ (t ^ 2 + y ^ 2)⁻¹ := by
  have hα : 0 ≤ ε * c ^ 2 / y := by positivity
  have hG : Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  simp only [gaussianLineKernel, holomorphicLineKernel, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ‖linePoint y t ^ (-(2 : ℤ))‖ *
        Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (norm_lineExp_le_one n hc hy t)) (by positivity)
    _ ≤ ‖linePoint y t ^ (-(2 : ℤ))‖ := mul_le_of_le_one_right (norm_nonneg _) hG
    _ = _ := norm_line_reciprocal_two hy t

theorem norm_gaussianLineDerivative_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) (t : ℝ) :
    ‖gaussianLineDerivative n c ε y t‖ ≤
      (‖lineParameter n c‖ / y ^ 2 + 3 / y) * (t ^ 2 + y ^ 2)⁻¹ := by
  let α : ℝ := ε * c ^ 2 / y
  let G : ℝ := Real.exp (-α * (t ^ 2 + y ^ 2))
  let Z : ℂ := linePoint y t
  let a : ℂ := lineParameter n c
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have hG1 : G ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  have hE := norm_lineExp_le_one n hc hy t
  have htri : ‖-a * Z ^ (-(4 : ℤ)) - 2 * Z ^ (-(3 : ℤ)) -
      ((2 * α * t : ℝ) : ℂ) * Z ^ (-(2 : ℤ))‖ ≤
        ‖a‖ * ‖Z ^ (-(4 : ℤ))‖ + 2 * ‖Z ^ (-(3 : ℤ))‖ +
          (2 * α * |t|) * ‖Z ^ (-(2 : ℤ))‖ := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans_eq
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hα]
    norm_num
  have hnorm : ‖gaussianLineDerivative n c ε y t‖ ≤
      G * (‖a‖ * ‖Z ^ (-(4 : ℤ))‖ + 2 * ‖Z ^ (-(3 : ℤ))‖ +
        (2 * α * |t|) * ‖Z ^ (-(2 : ℤ))‖) := by
    change ‖Complex.exp (a / Z) * (G : ℂ) * _‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hG0]
    apply (mul_le_mul_of_nonneg_left htri (mul_nonneg (norm_nonneg _) hG0)).trans
    have hS : 0 ≤ ‖a‖ * ‖Z ^ (-(4 : ℤ))‖ + 2 * ‖Z ^ (-(3 : ℤ))‖ +
        (2 * α * |t|) * ‖Z ^ (-(2 : ℤ))‖ := by positivity
    simpa only [mul_assoc] using mul_le_of_le_one_left (mul_nonneg hG0 hS) hE
  have h4 : G * ‖Z ^ (-(4 : ℤ))‖ ≤ (y ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ :=
    (mul_le_of_le_one_left (norm_nonneg _) hG1).trans (norm_line_reciprocal_le (by decide : 2 ≤ 4) hy t)
  have h3 : G * ‖Z ^ (-(3 : ℤ))‖ ≤ y⁻¹ * (t ^ 2 + y ^ 2)⁻¹ := by
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Z] using
      (mul_le_of_le_one_left (norm_nonneg _) hG1).trans (norm_line_reciprocal_le (by decide : 2 ≤ 3) hy t)
  have h2 : (2 * α * |t| * G) * ‖Z ^ (-(2 : ℤ))‖ ≤
      (1 / y) * (t ^ 2 + y ^ 2)⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right (gaussian_slope_bound hα hy t) (norm_nonneg (Z ^ (-(2 : ℤ))))
    rw [norm_line_reciprocal_two hy t] at hh
    simpa only [G, Z, norm_line_reciprocal_two hy t] using hh
  apply hnorm.trans
  calc
    _ = ‖a‖ * (G * ‖Z ^ (-(4 : ℤ))‖) + 2 * (G * ‖Z ^ (-(3 : ℤ))‖) +
        (2 * α * |t| * G) * ‖Z ^ (-(2 : ℤ))‖ := by ring
    _ ≤ ‖a‖ * ((y ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹) +
        2 * (y⁻¹ * (t ^ 2 + y ^ 2)⁻¹) + (1 / y) * (t ^ 2 + y ^ 2)⁻¹ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left h3 (by norm_num))) h2
    _ = _ := by dsimp [a]; ring

end

end Erdos287.HolomorphicPoincare
