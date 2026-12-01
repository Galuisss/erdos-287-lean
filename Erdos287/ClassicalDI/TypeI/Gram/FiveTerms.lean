import Erdos287.ClassicalDI.TypeI.Gram.Normalization
import Erdos287.ClassicalDI.TypeI.Cost

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section

open Payment

def gramScaleCost (x : ℝ) : ℝ := x ^ (8 * dyadicSlack)

theorem gramScaleCost_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ gramScaleCost x :=
  Real.one_le_rpow hx (by norm_num [dyadicSlack])

theorem gramScaleCost_payment {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    2 * gramScaleCost x ^ (4 : ℕ) ≤ sourceCost x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hCsp : 2 ≤ Threshold.spectralConstant :=
    (by linarith [Real.add_one_le_exp (1000000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000000).trans
      Threshold.exp_oneMillion_le_spectralConstant
  have hCsp1 : 1 ≤ Threshold.spectralConstant := by linarith
  have hCsp16 : 2 ≤ Threshold.spectralConstant ^ (16 : ℕ) := by
    apply hCsp.trans
    simpa only [pow_one] using
      (pow_le_pow_right₀ hCsp1 (by norm_num : (1 : ℕ) ≤ 16))
  unfold gramScaleCost sourceCost
  rw [← Real.rpow_mul_natCast hx0.le]
  exact mul_le_mul hCsp16
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [dyadicSlack, spectralLoss,
      DITail.omega, Erdos287.PairPrimeMoment.typeISmoothingExponent]))
    (Real.rpow_nonneg hx0.le _) (by positivity)

theorem normalized_gram_five_payment {x θ ξ ρ m D d R₀ C H a F K L : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m)
    (hD : 0 ≤ D) (hd : 1 ≤ d) (hR₀ : 0 < R₀) (hC : 0 < C) (hH : 0 ≤ H)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hF : 0 ≤ F) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (hDc : D ≤ L * x / x ^ m) (hFc : F ≤ L * x ^ θ) (hCc : C ≤ L * x ^ (ξ - ρ))
    (hheightD : a ^ 2 * H ≤ F * d ^ 2 * R₀ * C / x ^ m)
    (hheightF : a ^ 4 * H ^ 2 ≤ (F * d ^ 2 * R₀ * C / x ^ m) ^ 2 * a)
    (hHR : H ≤ x ^ θ * x ^ ρ)
    (hnatural : a * H ≤ L ^ (3 : ℕ) * (x ^ θ * x ^ ρ * x ^ (ξ - ρ) / x ^ m))
    (hKcap : K ≤ L ^ (6 : ℕ) * CorrectedBound.correctedKSq (x ^ θ) ((x ^ ρ) ^ 2)
      (x ^ ρ * H) (x ^ (ξ - ρ)) (x / x ^ m))
    (hcost : 2 * L ^ (4 : ℕ) ≤ sourceCost x) :
    Real.sqrt (diagonalLengthTerm (x ^ θ) D (x ^ m) d R₀ C x H a) +
      Real.sqrt (Real.sqrt (nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K)) ≤
        x ^ (-(τ / 4)) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hL0 : 0 ≤ L := by linarith
  have hA := sourceCost_nonneg hx0.le
  have hL2 : L ^ (2 : ℕ) ≤ sourceCost x :=
    ((pow_le_pow_right₀ hL (by norm_num : (2 : ℕ) ≤ 4)).trans
      (by nlinarith [pow_nonneg hL0 4] : L ^ (4 : ℕ) ≤ 2 * L ^ (4 : ℕ))).trans hcost
  have hA2 : L ^ (4 : ℕ) ≤ sourceCost x ^ (2 : ℕ) := by
    simpa only [← pow_mul, Nat.reduceMul] using pow_le_pow_left₀ (pow_nonneg hL0 2) hL2 2
  have hA4 : 2 * L ^ (13 : ℕ) ≤ sourceCost x ^ (4 : ℕ) := by
    calc
      _ ≤ 16 * L ^ (16 : ℕ) := mul_le_mul (by norm_num : (2 : ℝ) ≤ 16)
        (pow_le_pow_right₀ hL (by norm_num : (13 : ℕ) ≤ 16)) (pow_nonneg hL0 _) (by norm_num)
      _ = (2 * L ^ (4 : ℕ)) ^ (4 : ℕ) := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcost 4
  have hdiag := diagonalLengthTerm_bound (Real.rpow_nonneg hx0.le θ) hD
    (Real.rpow_pos_of_pos hx0 m) hd hR₀ hC hx0 hF hL (Real.rpow_nonneg hx0.le (ξ - ρ))
    hDc hFc hCc hheightD
  have hoff := nonzeroLengthFourth_four_terms (Real.rpow_nonneg hx0.le θ) hD
    (Real.rpow_pos_of_pos hx0 m) hd hR₀ hC hx0 ha0 ha1 hF hL hK
    (Real.rpow_nonneg hx0.le ρ) (Real.rpow_nonneg hx0.le (ξ - ρ)) hH hHR hDc hFc hheightF hnatural hKcap
  have hd0 : 0 ≤ diagonalLengthTerm (x ^ θ) D (x ^ m) d R₀ C x H a := by
    unfold diagonalLengthTerm outerGramFactor
    positivity
  have hw0 : 0 ≤ nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K := by
    unfold nonzeroLengthFourth
    positivity
  apply gramTypeI_from_cauchy_models hx1 h hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _ _ le_rfl
    (sourceCost_payment hx) (five_le_margin hx)
  · rw [Real.sq_sqrt hd0]
    exact hdiag.trans (mul_le_mul_of_nonneg_right hA2 (by positivity))
  · rw [show Real.sqrt (Real.sqrt (nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K)) ^ (4 : ℕ) =
        nonzeroLengthFourth (x ^ θ) D (x ^ m) d R₀ C x H a K by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
            Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hw0]]
    exact hoff.trans (mul_le_mul_of_nonneg_right hA4 (by unfold typeIFourthSum; positivity))

end

end Erdos287.ClassicalDI.TypeI.Gram
