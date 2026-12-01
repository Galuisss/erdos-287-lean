import Erdos287.RootDistributionReduction.TypeIIBoxCount
import Erdos287.RootDistributionReduction.TypeIIRegion
import Erdos287.RootDistributionReduction.SquarefreeFusion
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open SinglePrimeMoment BFMCoefficients Finset FactorableUpper

theorem cancel_deletion_decay {A x : ℝ}
    (h : A * Real.exp (-x / 8) ≤ Real.exp (-x / 16)) : A ≤ Real.exp (x / 16) := by
  have heq : Real.exp (-x / 8) * Real.exp (x / 8) = 1 := by
    rw [← Real.exp_add]
    rw [show -x / 8 + x / 8 = 0 by ring, Real.exp_zero]
  calc
    A = (A * Real.exp (-x / 8)) * Real.exp (x / 8) := by rw [mul_assoc, heq, mul_one]
    _ ≤ Real.exp (-x / 16) * Real.exp (x / 8) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = Real.exp (x / 16) := by rw [← Real.exp_add]; congr 1; ring

theorem exponential_loss_le_tiny_budget {v : ℝ} (hv : (10 : ℝ) ^ 60 ≤ v) :
    Real.exp ((v ^ (1 / 16 : ℝ)) / 16) ≤ Real.exp (v / (10 : ℝ) ^ 18) := by
  have hv0 : 0 ≤ v := (by positivity : (0 : ℝ) ≤ 10 ^ 60).trans hv
  have hv1 : 1 ≤ v := (by norm_num : (1 : ℝ) ≤ 10 ^ 60).trans hv
  have hw : (10 : ℝ) ^ 30 ≤ Real.sqrt v := by
    apply (Real.le_sqrt (by positivity) hv0).mpr
    norm_num at hv ⊢
    exact hv
  have hsmall : v ^ (1 / 16 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
  have hmul := mul_nonneg (sub_nonneg.mpr ((by norm_num : (10 : ℝ) ^ 18 ≤ 10 ^ 30).trans hw)) (Real.sqrt_nonneg v)
  have hlinear : Real.sqrt v * (10 : ℝ) ^ 18 ≤ v := by nlinarith only [hmul, Real.sq_sqrt hv0]
  apply Real.exp_le_exp.mpr
  exact (div_le_self (Real.rpow_nonneg hv0 _) (by norm_num : (1 : ℝ) ≤ 16)).trans
    (hsmall.trans ((le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 18)).mpr hlinear))

attribute [local irreducible] sieveDimension M26

theorem exponential_loss_le_tiny_rpow_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    Real.exp (((Real.log N) ^ (1 / 16 : ℝ)) / 16) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  simpa only [Real.rpow_def_of_pos (pos_of_M26_quarter_le hN), div_eq_mul_inv, one_div, one_mul] using
    exponential_loss_le_tiny_budget (log_scale_lower_M26 hN)

theorem regular_polylog_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) {J : ℕ} (hJ : J ≤ 10 ^ 20) :
    (100 * Real.log N) ^ J ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  (cancel_deletion_decay (deletion_polylog_budget_M26 hN hJ)).trans (exponential_loss_le_tiny_rpow_M26 hN)

set_option linter.constructorNameAsVariable false in
theorem actual_family_box_uniform_budget_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) [NeZero (codeModulus N)]
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T) :
    1000 * (∑ t : RosserFourierIndex N, ‖rosserFamilyCoefficient (largeRosserLevel N) t‖) *
      (hbDispersionBoxIndices B).card * (1 + Real.log (2 * (B : ℝ))) ^ 32 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
  (cancel_deletion_decay (actual_family_box_deletion_budget_M26 A hD hN i hB hTN hBT)).trans
    (exponential_loss_le_tiny_rpow_M26 hN)

theorem actual_wf_factor_uniform_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (f : ArithmeticFunction ℂ) (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    {r : ℕ} (hr : 0 < r) (hrN : (r : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖squarefreeArithmeticFactor f r‖ ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hJ : 10 ^ 18 + 6 ≤ sieveDimension :=
    (by norm_num [rootControlExponent] : 10 ^ 18 + 6 ≤ 2 * rootControlExponent).trans rootControlExponent_bound
  exact ((squarefreeArithmeticFactor_norm f r).trans (hf r)).trans (divisor_pow_le_tiny_rpow_M26 hN hr hrN hJ)

end

end Erdos287.PairPrimeMoment
