import Erdos287.HolomorphicPoincare.EndpointQExpansion
import Erdos287.HolomorphicPoincare.EndpointCoefficientBound
import Erdos287.HolomorphicPoincare.FractionalExpSum

/-! The actual endpoint has subquadratic growth uniformly on every full horizontal line. -/

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma weightTwoCoefficientConstant_nonneg (n : ℕ) : 0 ≤ weightTwoCoefficientConstant n := by
  unfold weightTwoCoefficientConstant
  positivity [weightTwoKernelConstant_pos]

lemma norm_weightTwoCoefficient_le_all {N n : ℕ} (hn : 0 < n) (m : ℕ) :
    ‖weightTwoCoefficient N n m‖ ≤
      weightTwoCoefficientConstant n * (m : ℝ) ^ (7 / 8 : ℝ) := by
  by_cases hm : m = 0
  · subst m; simp [weightTwoCoefficient]
  · exact norm_weightTwoCoefficient_le hn (Nat.pos_of_ne_zero hm)

theorem norm_weightTwoFunction_le_gamma {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    ‖weightTwoFunction N n z‖ ≤ weightTwoCoefficientConstant n *
      (Real.exp (2 * Real.pi * z.im) * (1 / (2 * Real.pi * z.im)) ^ (15 / 8 : ℝ) *
        Real.Gamma (15 / 8)) := by
  have hc : 0 < 2 * Real.pi * z.im := by positivity
  have henv := (fractionalExp_summable hc).mul_left (weightTwoCoefficientConstant n)
  have hb (m : ℕ) : ‖weightTwoCoefficient N n m * seed m z‖ ≤
      weightTwoCoefficientConstant n *
        ((m : ℝ) ^ (7 / 8 : ℝ) * Real.exp (-(2 * Real.pi * z.im * m))) := by
    rw [norm_mul, norm_seed]
    have he : -2 * Real.pi * m * z.im = -(2 * Real.pi * z.im * m) := by ring
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_weightTwoCoefficient_le_all hn m) (Real.exp_pos _).le
  have hnrm : Summable (fun m : ℕ => ‖weightTwoCoefficient N n m * seed m z‖) :=
    henv.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [← (hasSum_weightTwo_qExpansion hn z).tsum_eq]
  apply (norm_tsum_le_tsum_norm hnrm).trans
  apply (hnrm.tsum_le_tsum hb henv).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_fractionalExp_le hc)
    (weightTwoCoefficientConstant_nonneg n)

def weightTwoGrowthConstant (n : ℕ) : ℝ :=
  weightTwoCoefficientConstant n * Real.exp (2 * Real.pi) * Real.Gamma (15 / 8)

lemma weightTwoGrowthConstant_nonneg (n : ℕ) : 0 ≤ weightTwoGrowthConstant n := by
  unfold weightTwoGrowthConstant
  exact mul_nonneg (mul_nonneg (weightTwoCoefficientConstant_nonneg n) (Real.exp_pos _).le)
    (Real.Gamma_pos_of_pos (by norm_num)).le

/-- The exponent `15/8 < 2` supplies decay after slashing at every other rational cusp. -/
theorem norm_weightTwoFunction_le_subquadratic {N n : ℕ} (hn : 0 < n)
    (z : UpperHalfPlane) (hy : z.im ≤ 1) :
    ‖weightTwoFunction N n z‖ ≤ weightTwoGrowthConstant n * z.im ^ (-15 / 8 : ℝ) := by
  apply (norm_weightTwoFunction_le_gamma hn z).trans
  have he : Real.exp (2 * Real.pi * z.im) ≤ Real.exp (2 * Real.pi) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hi : 1 / (2 * Real.pi * z.im) ≤ 1 / z.im := by
    apply one_div_le_one_div_of_le z.im_pos
    nlinarith [Real.pi_gt_three, z.im_pos]
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (2 * Real.pi * z.im)) hi
    (by norm_num : (0 : ℝ) ≤ 15 / 8)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul he hp (by positivity) (Real.exp_pos _).le)
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 15 / 8)).le)
    (weightTwoCoefficientConstant_nonneg n)
  apply hh.trans_eq
  rw [one_div, Real.inv_rpow z.im_pos.le, ← Real.rpow_neg z.im_pos.le]
  unfold weightTwoGrowthConstant
  ring

end

end Erdos287.HolomorphicPoincare
