import Erdos287.ClassicalDI.TypeI.Smoothing.Coprime.CenteredTail
import Erdos287.RootDistributionReduction.ModerateTypeI.CoprimeTruncation.WidePowerBudget

namespace Erdos287.ClassicalDI.TypeI

noncomputable section

open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26
  Dispersion.GammaFactored.unitWFCoprimeTailPoint wfCommonDivisorPointMass wfCommonDivisorDensityMass

 theorem actual_WF_coprime_centered_cube_tail_M0 {n : ℕ} (A : IntegerTemplate sieveDimension)
    (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension) (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10))
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (f g : ArithmeticFunction ℂ)
    (hf : ∀ r, ‖f r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6))
    (hg : ∀ s, ‖g s‖ ≤ (s.divisors.card : ℝ) ^ (10 ^ 18 + 6)) (P : Finset (ℕ × ℕ))
    (T S : ℕ) (hT : (T : ℝ) ≤ N ^ (3 : ℕ)) (hS : (S : ℝ) ≤ N ^ (3 : ℕ))
    (hTS : ((T * S : ℕ) : ℝ) ≤ N ^ (3 : ℕ)) (Y D : ℕ)
    (hY : (Y : ℝ) ≤ N ^ (1 + 2 * DITail.omega)) (hDD : (D : ℝ) ≤ N ^ (3 / 5 : ℝ)) :
    N ^ (5 * DITail.omega) * (∑ m ∈ Icc 1 Y,
      ‖Dispersion.GammaFactored.unitWFCoprimeTailPoint A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D m‖) ≤
        N ^ (1 - typeISmoothingExponent / 2) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := hY.trans (by
    rw [← Real.rpow_natCast N 3]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega]))
  have hK : 0 < ⌊N ^ typeISmoothingExponent⌋₊ := by
    have hx : (1 : ℝ) ≤ N ^ typeISmoothingExponent := Real.one_le_rpow hN1 (by norm_num [typeISmoothingExponent])
    exact Nat.lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) (Nat.le_floor (by simpa only [Nat.cast_one] using hx))
  have hH : 2 * (10 ^ 18 + 6) + 3 ≤ sieveDimension :=
    (by norm_num [rootControlExponent] : 2 * (10 ^ 18 + 6) + 3 ≤ 2 * rootControlExponent).trans rootControlExponent_bound |>.trans Threshold.dimension_ge_legacy
  have hc := actual_wfCommonDivisorPointMass_cube_sum_M0 A e hD hN f g hf hg hH (Icc 1 T) (Icc 1 S) Y _ D hK hY3
  have hd := actual_wfCommonDivisorDensityMass_M0 A e hN f g hf hg T S _ D hT hS hTS hK
  let B := (Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊ + D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hdc : (Y : ℝ) * wfCommonDivisorDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g T S ⌊N ^ typeISmoothingExponent⌋₊ D ≤
      N ^ (9 * DITail.omega) * B := by
    calc
      _ ≤ (Y : ℝ) * (N ^ (7 / (10 : ℝ) ^ 18) / ⌊N ^ typeISmoothingExponent⌋₊) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = N ^ (7 / (10 : ℝ) ^ 18) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊) := by ring
      _ ≤ N ^ (9 * DITail.omega) * ((Y : ℝ) / ⌊N ^ typeISmoothingExponent⌋₊) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [B]; exact le_add_of_nonneg_right (Nat.cast_nonneg D)) (by positivity)
  have hsum : (∑ m ∈ Icc 1 Y,
      ‖Dispersion.GammaFactored.unitWFCoprimeTailPoint A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S ⌊N ^ typeISmoothingExponent⌋₊ D m‖) ≤
      2 * N ^ (9 * DITail.omega) * B := by
    calc
      _ ≤ ∑ m ∈ Icc 1 Y,
          (wfCommonDivisorPointMass A (preSieveCutoff sieveDimension) e
            (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))) f g
            (Ioc ⌊N ^ typeISmoothingExponent⌋₊ D) (Icc 1 T) (Icc 1 S) m +
          wfCommonDivisorDensityMass A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g T S ⌊N ^ typeISmoothingExponent⌋₊ D) := by
        apply sum_le_sum
        intro m hm
        exact unitWFCoprimeTailPoint_bound A e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)) f g P T S _ D m (mem_Icc.mp hm).1
      _ ≤ _ := by
        simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        linarith only [hc, hdc]
  have htwo : (2 : ℝ) ≤ N ^ DITail.omega := by
    apply le_trans _ (regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
    simp only [pow_one]
    linarith only [Threshold.one_le_log_of_quarter_le hN]
  calc
    _ ≤ N ^ (5 * DITail.omega) * (2 * N ^ (9 * DITail.omega) * B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * N ^ (14 * DITail.omega) * B := by
      rw [show N ^ (14 * DITail.omega) = N ^ (5 * DITail.omega) * N ^ (9 * DITail.omega) by
        rw [← Real.rpow_add hN0]; congr 1; ring]
      ring
    _ ≤ N ^ DITail.omega * N ^ (14 * DITail.omega) * B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htwo (by positivity)) hB
    _ = N ^ (15 * DITail.omega) * B := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ N ^ (100 / (10 : ℝ) ^ 18) * B := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])) hB
    _ ≤ _ := typeISquareDivisorTail_wide_power_budget_M26 (Threshold.legacy_quarter_le hN) (by simpa [DITail.omega, div_eq_mul_inv] using hY) hDD

end

end Erdos287.ClassicalDI.TypeI
