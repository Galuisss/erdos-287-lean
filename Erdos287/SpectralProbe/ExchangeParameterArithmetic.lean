module

public import Erdos287.SpectralProbe.ExchangeScaleArithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Admissible parameters and logarithmic costs in the two modulus exchanges. -/

@[expose] public section

namespace Erdos287.SpectralProbe

noncomputable section

lemma exchange_rpow_parameters {L P c : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hPL : P ≤ L ^ c) :
    1 ≤ L ^ c ∧ 1 ≤ L ^ (1 + c) / P ∧
      P * (L ^ (1 + c) / P) / L = L ^ c ∧
      L + P + L ^ c ≤ 3 * L ∧
      1 + Real.log (2 * (L ^ (1 + c) / P)) ≤ 2 * (1 + Real.log (2 * L)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hC1 : 1 ≤ L ^ c := Real.one_le_rpow hL hc0
  have hCL : L ^ c ≤ L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hc1
  have hPL' : P ≤ L := hPL.trans hCL
  have hY0 : 0 < L ^ (1 + c) / P := div_pos (Real.rpow_pos_of_pos hL0 _) hP0
  have hYL : L ≤ L ^ (1 + c) / P := by
    apply (le_div_iff₀ hP0).mpr
    calc
      L * P ≤ L * L ^ c := mul_le_mul_of_nonneg_left hPL hL0.le
      _ = L ^ (1 + c) := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hYupper : L ^ (1 + c) / P ≤ L ^ (2 : ℕ) := by
    calc
      _ ≤ L ^ (1 + c) := div_le_self (Real.rpow_nonneg hL0.le _) hP
      _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = _ := Real.rpow_two L
  refine ⟨hC1, hL.trans hYL, ?_, by linarith, ?_⟩
  · calc
      _ = L ^ (1 + c) / L ^ (1 : ℝ) := by rw [Real.rpow_one]; field_simp
      _ = L ^ c := by rw [← Real.rpow_sub hL0]; congr 1; ring
  · have hlog := Real.log_le_log (mul_pos (by norm_num) hY0)
      (mul_le_mul_of_nonneg_left hYupper (by norm_num : (0 : ℝ) ≤ 2))
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hL0.ne'),
      Real.log_pow] at hlog
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne']
    linarith

lemma first_exchange_parameters {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (25 / 32 : ℝ)) :
    1 ≤ L ^ (25 / 32 : ℝ) ∧ 1 ≤ L ^ (57 / 32 : ℝ) / P ∧
      P * (L ^ (57 / 32 : ℝ) / P) / L = L ^ (25 / 32 : ℝ) ∧
      L + P + L ^ (25 / 32 : ℝ) ≤ 3 * L ∧
      1 + Real.log (2 * (L ^ (57 / 32 : ℝ) / P)) ≤ 2 * (1 + Real.log (2 * L)) := by
  simpa only [show (1 : ℝ) + 25 / 32 = 57 / 32 by norm_num] using
    exchange_rpow_parameters hL hP (by norm_num : (0 : ℝ) ≤ 25 / 32) (by norm_num) hPL

lemma second_exchange_parameters {L P : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hPL : P ≤ L ^ (375 / 512 : ℝ)) :
    1 ≤ L ^ (15 / 16 : ℝ) ∧ 1 ≤ L ^ (31 / 16 : ℝ) / P ∧
      P * (L ^ (31 / 16 : ℝ) / P) / L = L ^ (15 / 16 : ℝ) ∧
      L + P + L ^ (15 / 16 : ℝ) ≤ 3 * L ∧
      1 + Real.log (2 * (L ^ (31 / 16 : ℝ) / P)) ≤ 2 * (1 + Real.log (2 * L)) := by
  have hPL' : P ≤ L ^ (15 / 16 : ℝ) := hPL.trans
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (375 / 512 : ℝ) ≤ 15 / 16))
  simpa only [show (1 : ℝ) + 15 / 16 = 31 / 16 by norm_num] using
    exchange_rpow_parameters hL hP (by norm_num : (0 : ℝ) ≤ 15 / 16) (by norm_num) hPL'

lemma exchange_dyadic_logarithm {L L' : ℝ} (hL : 1 ≤ L) (hL' : 0 < L')
    (hupper : L' ≤ (2 : ℝ) ^ 17 * L) :
    1 + Real.log (2 * L') ≤ 18 * (1 + Real.log (2 * L)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hh := Real.log_le_log (mul_pos (by norm_num) hL')
    (mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2))
  have he : 2 * ((2 : ℝ) ^ 17 * L) = (2 : ℝ) ^ 18 * L := by ring
  rw [he, Real.log_mul (by norm_num : (2 : ℝ) ^ 18 ≠ 0) hL0.ne', Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne']
  have hl := Real.log_nonneg hL
  linarith

end
end Erdos287.SpectralProbe
