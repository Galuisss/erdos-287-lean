import Erdos287.RootDistributionReduction.TypeIISharedShort.Payment.NativeFactor
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

open DIBilinear DIAverage DIMellin

attribute [local irreducible] sieveDimension M26

theorem typeIISharedPayment_log_factor_M26 {N Z : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hZ : 0 < Z) (hZN : Z ≤ N ^ (3 : ℕ)) :
    1 + Real.log (2 * Z) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hL := one_le_log_of_M26_quarter_le hN
  have hh := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hZ)
    (mul_le_mul_of_nonneg_left hZN (by norm_num : (0 : ℝ) ≤ 2))
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hN0.ne'), Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hp := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
  simp only [pow_one] at hp
  apply le_trans _ hp
  linarith only [hh, hL, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]

theorem typeIISharedPayment_log_envelope_M26 {N Y L : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (hYN : Y ≤ N ^ (3 : ℕ)) (hLN : L ≤ N ^ (3 : ℕ)) :
    4 * Real.exp 4200000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * L)) ≤
      N ^ (3 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hc : 4 * Real.exp 4200000 ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    apply Real.le_rpow_of_log_le hN0
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
    nlinarith only [log_scale_lower_M26 hN, Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4)]
  have hY0 := zero_lt_one.trans_le hY
  have hL0 := zero_lt_one.trans_le hL
  have hlogY : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2 * Y by linarith only [hY])]
  have hlogL : 0 ≤ 1 + Real.log (2 * L) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2 * L by linarith only [hL])]
  calc
    _ ≤ (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18)) * N ^ (1 / (10 : ℝ) ^ 18) := by
      exact mul_le_mul (mul_le_mul hc (typeIISharedPayment_log_factor_M26 hN hY0 hYN)
        hlogY (by positivity)) (typeIISharedPayment_log_factor_M26 hN hL0 hLN) hlogL (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring

theorem typeIISharedPayment_fixed_block_M26 {N Q R V U v D C P T Y E b : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hQ : 0 < Q) (hR : 0 ≤ R) (hV : 0 < V) (hU : 1 < U) (hv : 1 ≤ v)
    (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hT : 0 ≤ T) (hY : 1 ≤ Y) (hb : 1 ≤ b)
    (hbN : b ≤ N ^ (1 / (10 : ℝ) ^ 18)) (hYN : Y ≤ N ^ (3 : ℕ))
    (hUVN : U * v ≤ N ^ (3 : ℕ))
    (hTL : T ≤ U * v) (hP₀L : 2 * v * C / D ≤ U * v)
    (hUl : Q * V ^ 2 ≤ b * U) (hUu : U ≤ b * Q * V ^ 2) (hvu : v ≤ b * Q)
    (hDu : D ≤ b * R) (hCu : C ≤ b * R * V) :
    Real.exp 4200000 * blockCoefficient U v P T Y D (naturalSourceGain 0 (2 * v * C / D) P)
        E (fixedLevelGain U (C / (2 * Real.pi))) ≤
      N ^ (7 / (10 : ℝ) ^ 18) * Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E *
        max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ)) := by
  have hN0 := pos_of_M26_quarter_le hN
  have he := typeIISharedPayment_fixed_block_bound (E := E) hQ hR hV hU hv hD hC hP hT hY hb
    hTL hP₀L hUl hUu hvu hDu hCu
  have hc := typeIISharedPayment_log_envelope_M26 hN hY
    (one_le_mul_of_one_le_of_one_le hU.le hv) hYN hUVN
  have hb4 : b ^ (4 : ℕ) ≤ N ^ (4 / (10 : ℝ) ^ 18) := by
    apply (pow_le_pow_left₀ (zero_le_one.trans hb) hbN 4).trans_eq
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  calc
    _ ≤ _ := he
    _ = (4 * Real.exp 4200000 * (1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * v))) * b ^ 4) *
        (Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ))) := by ring
    _ ≤ (N ^ (3 / (10 : ℝ) ^ 18) * N ^ (4 / (10 : ℝ) ^ 18)) *
        (Q ^ 2 * R * V ^ (5 / 2 : ℝ) * Real.sqrt E * max 1 ((R ^ 2 / Q) ^ (7 / 64 : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hc hb4 (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN0,
        show (3 / (10 : ℝ) ^ 18 + 4 / (10 : ℝ) ^ 18) = 7 / (10 : ℝ) ^ 18 by ring]
      ring

end
end Erdos287.PairPrimeMoment
