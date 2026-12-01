module

public import Erdos287.HolomorphicPoincare.CuspForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A subquadratic bound at the real boundary forces weight-two decay at every rational cusp. -/

@[expose] public section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set
open scoped MatrixGroups ModularForm Topology

def cuspDenominatorConstant (a : SL(2, ℤ)) (A : ℝ) : ℝ :=
  |(a 1 0 : ℝ)| * (A + 1) + |(a 1 1 : ℝ)|

lemma denom_verticalStrip_bounds (a : SL(2, ℤ)) (hc : a 1 0 ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) (z : UpperHalfPlane) (hx : |z.re| ≤ A) (hy : 1 ≤ z.im) :
    z.im ≤ ‖denom a z‖ ∧ ‖denom a z‖ ≤ cuspDenominatorConstant a A * z.im := by
  have hc1 : (1 : ℝ) ≤ |(a 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hlo : |(a 1 0 : ℝ)| * z.im ≤ ‖denom a z‖ := by
    have he : |(denom a z).im| = |(a 1 0 : ℝ)| * z.im := by
      rw [ModularGroup.denom_apply]
      simp [Complex.mul_im, abs_mul, abs_of_pos z.im_pos]
    rw [← he]
    exact Complex.abs_im_le_norm _
  refine ⟨(by nlinarith [z.im_pos]), ?_⟩
  have hz : ‖(z : ℂ)‖ ≤ (A + 1) * z.im := by
    have hh := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
    change ‖(z : ℂ)‖ ≤ |z.re| + |z.im| at hh
    rw [abs_of_pos z.im_pos] at hh
    nlinarith
  rw [ModularGroup.denom_apply]
  have hnc : ‖(a 1 0 : ℂ)‖ = |(a 1 0 : ℝ)| := by simp
  have hnd : ‖(a 1 1 : ℂ)‖ = |(a 1 1 : ℝ)| := by simp
  have hh0 := norm_add_le ((a 1 0 : ℂ) * z) (a 1 1 : ℂ)
  rw [norm_mul, hnc, hnd] at hh0
  have hh := hh0.trans
    (add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg (a 1 0 : ℝ)))
      (show |(a 1 1 : ℝ)| ≤ |(a 1 1 : ℝ)| * z.im by nlinarith [abs_nonneg (a 1 1 : ℝ)]))
  simpa only [norm_mul, Complex.norm_intCast, ← Int.cast_abs, cuspDenominatorConstant,
    add_mul, mul_assoc] using hh

lemma subquadratic_slash_bound {f : UpperHalfPlane → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z, z.im ≤ 1 → ‖f z‖ ≤ C * z.im ^ (-15 / 8 : ℝ))
    (a : SL(2, ℤ)) (hc : a 1 0 ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    (z : UpperHalfPlane) (hx : |z.re| ≤ A) (hy : 1 ≤ z.im) :
    ‖(f ∣[(2 : ℤ)] a) z‖ ≤
      (C * (cuspDenominatorConstant a A) ^ (7 / 4 : ℝ)) * z.im ^ (-1 / 8 : ℝ) := by
  let D : ℝ := ‖denom a z‖
  obtain ⟨hlo, hup⟩ := denom_verticalStrip_bounds a hc hA z hx hy
  have hD : 0 < D := lt_of_lt_of_le z.im_pos hlo
  have hB : 0 < cuspDenominatorConstant a A := by
    have hcR : (a 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold cuspDenominatorConstant
    positivity
  have him : (a • z).im = z.im / D ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have him1 : (a • z).im ≤ 1 := by
    rw [him]
    apply (div_le_one (sq_pos_of_pos hD)).mpr
    nlinarith
  have he : (z.im / D ^ 2) ^ (-15 / 8 : ℝ) * (D ^ 2)⁻¹ =
      z.im ^ (-15 / 8 : ℝ) * D ^ (7 / 4 : ℝ) := by
    have hpow : (D ^ 2) ^ (-15 / 8 : ℝ) = D ^ (-15 / 4 : ℝ) := by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le]
      norm_num
    have hinv : (D ^ 2)⁻¹ = D ^ (-2 : ℝ) := by rw [Real.rpow_neg hD.le, Real.rpow_two]
    rw [Real.div_rpow z.im_pos.le (sq_nonneg D), hpow, hinv,
      div_eq_mul_inv, ← Real.rpow_neg hD.le]
    rw [mul_assoc, ← Real.rpow_add hD]
    norm_num
  have hb := Real.rpow_le_rpow (norm_nonneg (denom a z)) hup (by norm_num : (0 : ℝ) ≤ 7 / 4)
  simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, norm_mul, norm_inv, norm_pow]
  apply (mul_le_mul_of_nonneg_right (hf (a • z) him1) (by positivity : 0 ≤ (D ^ 2)⁻¹)).trans
  rw [him, mul_assoc, he]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hC (Real.rpow_nonneg z.im_pos.le _))).trans_eq
  rw [Real.mul_rpow hB.le z.im_pos.le]
  have hp : z.im ^ (-15 / 8 : ℝ) * z.im ^ (7 / 4 : ℝ) = z.im ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_add z.im_pos]
    norm_num
  calc
    _ = C * cuspDenominatorConstant a A ^ (7 / 4 : ℝ) *
        (z.im ^ (-15 / 8 : ℝ) * z.im ^ (7 / 4 : ℝ)) := by ring
    _ = _ := by rw [hp]

end

end Erdos287.HolomorphicPoincare
