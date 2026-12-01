import Erdos287.RootDistributionReduction.HBMovingWindow
import Erdos287.RootDistributionReduction.HBEnvelope
import Erdos287.RootDistributionReduction.SmoothRows

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26

theorem hb_left_coefficient_uniform_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (c u : ℕ)
    (hu : 0 < u) (huN : (u : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖(dyadicArithmeticFactor (hbBoxLeft U j box selection) c u : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hlog := hb_log_box_factor_M26 A hD hN i hB hTN hBT
  have hlogN : 0 ≤ Real.log N := (Real.log_pos (one_lt_of_M26_quarter_le hN)).le
  have hlogB : 0 ≤ 1 + Real.log (2 * (B : ℝ)) := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hh := Real.log_nonneg (show 1 ≤ 2 * (B : ℝ) by linarith only [hB1])
    linarith only [hh]
  have hlog8 : (1 + Real.log (2 * (B : ℝ))) ^ 8 ≤ N ^ (1 / (10 : ℝ) ^ 18) :=
    (pow_le_pow_left₀ hlogB (by linarith only [hlog, hlogN]) 8).trans
      (regular_polylog_budget_M26 hN (by norm_num : 8 ≤ 10 ^ 20))
  have hJ : 8 ≤ sieveDimension := (by norm_num : 8 ≤ 26).trans sieveDimension_ge_26
  have hdiv := divisor_pow_le_tiny_rpow_M26 hN hu huN hJ
  have hraw := (abs_dyadicArithmeticFactor_le (hbBoxLeft U j box selection) c u).trans
    (hb_box_convolution_abs_bound U j B hB hj hj4 box hbox selection u)
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply hraw.trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) := mul_le_mul hlog8 hdiv (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem hb_long_weight_uniform_M26 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (i : Fin sieveDimension) {B T : ℕ} (hB : 0 < B) (hTN : (T : ℝ) ≤ 10 * N) (hBT : B ≤ A.primeForm i T)
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (c u short : ℕ)
    (hu : 0 < u) (huN : (u : ℝ) ≤ N ^ (3 : ℕ)) (hs : 0 < short) (hsN : (short : ℝ) ≤ N ^ (3 : ℕ))
    (g : ArithmeticFunction ℂ) (hg : ∀ r, ‖g r‖ ≤ (r.divisors.card : ℝ) ^ (10 ^ 18 + 6)) :
    ‖(dyadicArithmeticFactor (hbBoxLeft U j box selection) c u : ℂ)‖ ^ 2 *
      ‖squarefreeArithmeticFactor g short‖ ^ 2 ≤ N ^ (6 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hleft := hb_left_coefficient_uniform_M26 A hD hN i hB hTN hBT U j hj hj4 box hbox selection c u hu huN
  have hshort := actual_wf_factor_uniform_M26 hN g hg hs hsN
  calc
    _ ≤ (N ^ (2 / (10 : ℝ) ^ 18)) ^ 2 * (N ^ (1 / (10 : ℝ) ^ 18)) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hleft 2) (pow_le_pow_left₀ (norm_nonneg _) hshort 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      congr 1
      norm_num

end

end Erdos287.PairPrimeMoment
