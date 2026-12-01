import Erdos287.ClassicalDI.TypeI.Plain

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem hb_log_cost_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) :
    (1 + Real.log (2 * (B : ℝ))) ^ (8 : ℕ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hNold := Threshold.legacy_quarter_le hN
  have hN0 := Threshold.pos_of_quarter_le hN
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hlog := Real.log_le_log hB0 hBN
  rw [Real.log_rpow hN0] at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
  have h8 : 1 + Real.log (2 * (B : ℝ)) ≤ 100 * Real.log N := by
    rw [Real.log_mul (by norm_num) hB0.ne']
    nlinarith only [hlog, hlog2, hv]
  have hnonneg : 0 ≤ 1 + Real.log (2 * (B : ℝ)) := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have := Real.log_nonneg (show 1 ≤ 2 * (B : ℝ) by linarith)
    linarith
  exact (pow_le_pow_left₀ hnonneg h8 8).trans
    (regular_polylog_budget_M26 hNold (by norm_num : (8 : ℕ) ≤ 10 ^ 20))

theorem hb_right_plain_uniform_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (v : ℕ)
    (hv : 0 < v) (hvN : (v : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖(hbBoxRight U j box selection v : ℂ)‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hraw := hb_box_convolution_abs_bound U j B hB hj hj4 box hbox selectionᶜ v
  have hlog := hb_log_cost_M0 hN hB hBN
  have hdiv := divisor_pow_le_tiny_rpow_M26 (Threshold.legacy_quarter_le hN) hv hvN
    ((by norm_num : 8 ≤ 26).trans Erdos287.sieveDimension_ge_26)
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply hraw.trans
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul hlog hdiv (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

theorem hb_plain_short_l1_power_M0 {N α : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hα : α ≤ 3) {B : ℕ} (hB : 0 < B)
    (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (V : Finset ℕ)
    (hV : ∀ v ∈ V, 0 < v ∧ (v : ℝ) ≤ N ^ α) :
    (∑ v ∈ V, ‖(hbBoxRight U j box selection v : ℂ)‖) ≤ N ^ (α + 2 / (10 : ℝ) ^ 18) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hpow : N ^ α ≤ N ^ (3 : ℕ) :=
    (Real.rpow_le_rpow_of_exponent_le hN1 hα).trans_eq (Real.rpow_natCast N 3)
  have hp (v : ℕ) (hv : v ∈ V) := hb_right_plain_uniform_M0 hN hB hBN U j hj hj4 box hbox
    selection v (hV v hv).1 ((hV v hv).2.trans hpow)
  have hc := positive_nat_finset_card_le V (by positivity) hV
  calc
    _ ≤ ∑ _v ∈ V, N ^ (2 / (10 : ℝ) ^ 18) := sum_le_sum hp
    _ = (V.card : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N ^ α * N ^ (2 / (10 : ℝ) ^ 18) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := (Real.rpow_add hN0 _ _).symm

end
end Erdos287.ClassicalDI.TypeI
