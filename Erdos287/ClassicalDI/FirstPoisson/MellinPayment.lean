import Erdos287.ClassicalDI.FirstPoisson.Transition
import Erdos287.ClassicalDI.Threshold.LegacyPayments

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open MeasureTheory
open Erdos287.PairPrimeMoment

attribute [local irreducible] DICutoff.order fixedSourceConstant ClassicalDI.M0

private theorem exp_three_le : Real.exp 3 ≤ 27 := by
  have hh := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 3
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  exact hh

theorem mellinConstant12_two_le_exp : mellinConstant 12 2 ≤ Real.exp 1000000 := by
  have h : mellinConstant 12 2 ≤ (2 : ℝ) ^ 13 *
      (9 * 2 ^ 14 * (16 * (DICutoff.order + 1 : ℝ)) ^ 14 * (2 * 27) ^ 2 *
        (5 * (22 * (16 * (DICutoff.order + 1 : ℝ) + 32)) ^ 16)) * 4 := by
    unfold mellinConstant profileBudget eulerBudget
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat, abs_zero, add_zero, one_pow, mul_one]
    gcongr
    · nlinarith only [pow_le_pow_left₀ (Real.exp_nonneg 3) exp_three_le 2]
    · exact Real.pi_lt_four.le
  apply h.trans
  apply le_trans _ ((pow_le_pow_right₀ fixedSourceConstant_one_le
    (by norm_num : (4 : ℕ) ≤ 15)).trans fixedSourceConstant_pow_fifteen)
  norm_num [DICutoff.order, fixedSourceConstant]

theorem mellinConstant8_two_le_exp : mellinConstant 8 2 ≤ Real.exp 1000000 := by
  have h : mellinConstant 8 2 ≤ (2 : ℝ) ^ 9 *
      (9 * 2 ^ 10 * (16 * (DICutoff.order + 1 : ℝ)) ^ 10 * (2 * 27) ^ 2 *
        (5 * (18 * (16 * (DICutoff.order + 1 : ℝ) + 24)) ^ 12)) * 4 := by
    unfold mellinConstant profileBudget eulerBudget
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat, abs_zero, add_zero, one_pow, mul_one]
    gcongr
    · nlinarith only [pow_le_pow_left₀ (Real.exp_nonneg 3) exp_three_le 2]
    · exact Real.pi_lt_four.le
  apply h.trans
  apply le_trans _ ((pow_le_pow_right₀ fixedSourceConstant_one_le
    (by norm_num : (4 : ℕ) ≤ 15)).trans fixedSourceConstant_pow_fifteen)
  norm_num [DICutoff.order, fixedSourceConstant]

theorem firstDensity_weighted12_transition_exp (τ : ℝ) {Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ (12 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) ≤
      Real.exp 1000000 * (1 + |τ|) ^ (16 : ℕ) * (Hnat / H) ^ (2 : ℕ) :=
  (firstDensity_weighted12_transition τ hHnat hH).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right mellinConstant12_two_le_exp (by positivity)) (by positivity))

theorem firstDensity_weighted8_transition_exp (τ : ℝ) {Hnat H : ℝ}
    (hHnat : 0 < Hnat) (hH : 0 < H) :
    (∫ t : ℝ, (1 + |t|) ^ (8 : ℕ) *
      ‖typeIFirstMellinDensity DICutoff.order τ (H / Hnat) t‖) ≤
      Real.exp 1000000 * (1 + |τ|) ^ (12 : ℕ) * (Hnat / H) ^ (2 : ℕ) :=
  (firstDensity_weighted8_transition τ hHnat hH).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right mellinConstant8_two_le_exp (by positivity)) (by positivity))

theorem mellinConstant12_two_payment {x : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x) :
    mellinConstant 12 2 ≤ x ^ (1 / (10 : ℝ) ^ 12) :=
  (mellinConstant12_two_le_exp.trans Threshold.exp_oneMillion_le_spectralConstant).trans
    (Threshold.spectralConstant_le_tiny_power hx)

end
end Erdos287.ClassicalDI.FirstPoisson
