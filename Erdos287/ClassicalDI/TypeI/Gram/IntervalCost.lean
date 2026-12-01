import Erdos287.ClassicalDI.TypeI.Gram.CostPayment

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Payment Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Threshold.spectralConstant

def gramLengthCost (x : ℝ) : ℝ := x ^ (2 * dyadicSlack)

def intervalNumericalCoefficient (x N B : ℝ) : ℝ :=
  4 * B * N ^ (5 * DITail.omega) * Real.exp 1000000 * Real.sqrt (nativeNumericalCost x) *
    x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) * (2 * gramLengthCost x ^ (5 : ℕ))

theorem gramLengthCost_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ gramLengthCost x :=
  Real.one_le_rpow hx (by norm_num [dyadicSlack])

theorem nativeNumericalCost_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ nativeNumericalCost x := by
  unfold nativeNumericalCost
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ Threshold.one_le_spectralConstant)
    (Real.one_le_rpow hx (by norm_num [IntervalMean.d, DITail.omega]))

theorem interval_numerical_coefficient_payment {x N B : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hN : 0 ≤ N) (hNx : N ≤ x)
    (hB : 0 ≤ B) (hBc : B ≤ x ^ DITail.omega) :
    intervalNumericalCoefficient x N B ≤
      (2 * gramScaleCost x ^ (4 : ℕ)) * gramOuterCost x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hC : (4 : ℝ) ≤ Threshold.spectralConstant :=
    (by linarith [Real.add_one_le_exp (1000000 : ℝ)] : (4 : ℝ) ≤ Real.exp 1000000).trans
      Threshold.exp_oneMillion_le_spectralConstant
  have hExp : 4 * Real.exp 1000000 ≤ Threshold.spectralConstant ^ (2 : ℕ) := by
    simpa only [pow_two] using mul_le_mul hC Threshold.exp_oneMillion_le_spectralConstant
      (Real.exp_nonneg _) Threshold.spectralConstant_pos.le
  have hNum1 := nativeNumericalCost_one_le hx1
  have hSqrt : Real.sqrt (nativeNumericalCost x) ≤ nativeNumericalCost x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith⟩
  have hPower : B * N ^ (5 * DITail.omega) * x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) ≤
      x ^ (37 * typeISmoothingExponent + 100 * DITail.omega) := by
    calc
      _ ≤ x ^ DITail.omega * x ^ (5 * DITail.omega) *
          x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hBc
          (Real.rpow_le_rpow hN hNx (by norm_num [DITail.omega]))
          (Real.rpow_nonneg hN _) (Real.rpow_nonneg hx0.le _)) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (37 * typeISmoothingExponent + 16 * DITail.omega) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [DITail.omega])
  have hConst : 4 * B * N ^ (5 * DITail.omega) * Real.exp 1000000 *
      Real.sqrt (nativeNumericalCost x) * x ^ (37 * typeISmoothingExponent + 10 * DITail.omega) ≤
      gramOuterCost x := by
    apply le_trans _ (gram_actual_constants_payment hx)
    have hh := mul_le_mul (mul_le_mul hExp hSqrt (Real.sqrt_nonneg _) (by positivity)) hPower
      (by positivity) (by positivity)
    convert hh using 1 <;> ring
  have hLength : gramLengthCost x ^ (5 : ℕ) ≤ gramScaleCost x ^ (4 : ℕ) := by
    unfold gramLengthCost gramScaleCost
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [dyadicSlack])
  unfold intervalNumericalCoefficient
  have hLg0 : 0 ≤ gramLengthCost x := zero_le_one.trans (gramLengthCost_one_le hx1)
  have hh := mul_le_mul hConst (mul_le_mul_of_nonneg_left hLength (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (by unfold gramOuterCost; positivity)
  convert hh using 1 <;> ring

theorem interval_common_five_payment {x N B θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (hN : 0 ≤ N) (hNx : N ≤ x)
    (hB : 0 ≤ B) (hBc : B ≤ x ^ DITail.omega) (h : TypeIRegion θ ξ ρ m) :
    intervalNumericalCoefficient x N B * (∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i) ≤
      x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11) := by
  apply le_trans _ (gram_five_common_payment hx h)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Threshold.pos_of_quarter_le hx).le _)
  exact (interval_numerical_coefficient_payment hx hN hNx hB hBc).trans
    (by simpa only [mul_assoc, mul_left_comm, mul_comm] using gramOuterCost_scale_payment hx)

end
end Erdos287.ClassicalDI.TypeI.Gram
