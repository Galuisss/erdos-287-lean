import Erdos287.ClassicalDI.TypeI.Gram.Unpaid
import Erdos287.ClassicalDI.TypeI.Gram.NumericalCost

namespace Erdos287.ClassicalDI.TypeI.Gram

noncomputable section
open Payment Erdos287.PairPrimeMoment

attribute [local irreducible] M0 sieveDimension Threshold.spectralConstant

def gramOuterCost (x : ℝ) : ℝ :=
  Threshold.spectralConstant ^ (8 : ℕ) *
    x ^ (64 * typeISmoothingExponent + 32 * spectralLoss + 256 * DITail.omega)

theorem gram_actual_constants_payment {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    Threshold.spectralConstant ^ (2 : ℕ) * nativeNumericalCost x *
      x ^ (37 * typeISmoothingExponent + 100 * DITail.omega) ≤ gramOuterCost x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  unfold nativeNumericalCost gramOuterCost
  rw [show Threshold.spectralConstant ^ (2 : ℕ) *
      (Threshold.spectralConstant ^ (2 : ℕ) * x ^ (30 * IntervalMean.d + 20 * DITail.omega)) *
      x ^ (37 * typeISmoothingExponent + 100 * DITail.omega) =
      Threshold.spectralConstant ^ (4 : ℕ) * (x ^ (30 * IntervalMean.d + 20 * DITail.omega) *
        x ^ (37 * typeISmoothingExponent + 100 * DITail.omega)) by ring,
    ← Real.rpow_add hx0]
  exact mul_le_mul (pow_le_pow_right₀ Threshold.one_le_spectralConstant (by norm_num : (4 : ℕ) ≤ 8))
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [typeISmoothingExponent,
      spectralLoss, IntervalMean.d, DITail.omega])) (by positivity) (by positivity)

theorem gramOuterCost_scale_payment {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    2 * gramOuterCost x * gramScaleCost x ^ (4 : ℕ) ≤ sourceCost x := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hC : (2 : ℝ) ≤ Threshold.spectralConstant :=
    (by linarith [Real.add_one_le_exp (1000000 : ℝ)] : (2 : ℝ) ≤ Real.exp 1000000).trans
      Threshold.exp_oneMillion_le_spectralConstant
  have hB : 2 ≤ gramOuterCost x := by
    apply hC.trans
    apply (show Threshold.spectralConstant ≤ Threshold.spectralConstant ^ (8 : ℕ) by
      simpa only [pow_one] using pow_le_pow_right₀ Threshold.one_le_spectralConstant
        (by norm_num : (1 : ℕ) ≤ 8)).trans
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_rpow hx1 (by norm_num [typeISmoothingExponent, spectralLoss, DITail.omega])
  have he : gramOuterCost x ^ (2 : ℕ) * gramScaleCost x ^ (4 : ℕ) = sourceCost x := by
    unfold gramOuterCost gramScaleCost sourceCost
    rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_mul_natCast hx0.le, mul_assoc, ← Real.rpow_add hx0]
    congr 2 <;> norm_num <;> ring
  rw [← he]
  exact mul_le_mul_of_nonneg_right (by nlinarith : 2 * gramOuterCost x ≤ gramOuterCost x ^ (2 : ℕ))
    (by positivity)

theorem sourceCost_payment_margin {x : ℝ} (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    sourceCost x ≤ x ^ (τ / 16 - 2 / (10 : ℝ) ^ 11) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hsp := pow_le_pow_left₀ Threshold.spectralConstant_pos.le
    (Threshold.spectralConstant_le_tiny_power hx) 16
  unfold sourceCost
  apply (mul_le_mul_of_nonneg_right hsp (by positivity)).trans
  rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  norm_num [τ, spectralLoss, DITail.omega, dyadicSlack, typeISmoothingExponent]

theorem gram_five_common_payment {x θ ξ ρ m : ℝ}
    (hx : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) (h : TypeIRegion θ ξ ρ m) :
    sourceCost x * (∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i) ≤
      x ^ (-(τ / 4) - 2 / (10 : ℝ) ^ 11) := by
  have hx0 := Threshold.pos_of_quarter_le hx
  have hx1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hx)).le
  have hs : (∑ i : Fin 5, x ^ gramTypeIExponents θ ξ ρ m i) ≤ 5 * x ^ (-(3 * τ / 8)) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
      (fun i _ => Real.rpow_le_rpow_of_exponent_le hx1 (gramTypeI_exponents h i))
    simpa using hh
  calc
    _ ≤ x ^ (τ / 16 - 2 / (10 : ℝ) ^ 11) * (5 * x ^ (-(3 * τ / 8))) :=
      mul_le_mul (sourceCost_payment_margin hx) hs (by positivity) (by positivity)
    _ ≤ x ^ (τ / 16 - 2 / (10 : ℝ) ^ 11) * (x ^ (τ / 16) * x ^ (-(3 * τ / 8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (five_le_margin hx) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring

end
end Erdos287.ClassicalDI.TypeI.Gram
