import Erdos287.ClassicalDI.TypeI.Smoothing.Ramanujan

namespace Erdos287.ClassicalDI.TypeI

noncomputable section
open Finset SinglePrimeMoment SieveModel Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem hb_endpoint_cap_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (U j : ℕ) (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (i : Fin (HeathBrown.factors U j).length) :
    ((2 * (2 ^ box i) - 1 : ℕ) : ℝ) ≤ N ^ (3 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hN2 : (2 : ℝ) ≤ N := (by norm_num : (2 : ℝ) ≤ 10 ^ 60).trans
    ((log_scale_lower_M26 (Threshold.legacy_quarter_le hN)).trans (Real.log_le_self hN0.le))
  have hi := (Fintype.mem_piFinset.mp hbox) i
  have hMb : (2 : ℕ) ^ box i ≤ B :=
    (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (Nat.pow_log_le_self 2 hB.ne')
  have hB2 : (B : ℝ) ≤ N ^ (2 : ℕ) := hBN.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_natCast N 2))
  calc
    _ ≤ ((2 * (2 ^ box i) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 * (2 ^ box i)) 1
    _ = 2 * ((2 ^ box i : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ 2 * (B : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hMb
    _ ≤ N * N ^ (2 : ℕ) := mul_le_mul hN2 hB2 (Nat.cast_nonneg _) hN0.le
    _ = _ := by ring

theorem pairCarrier_card_le_square_M0 {n : ℕ} (e : (Fin 2 ⊕ Fin n) ≃ Fin sieveDimension)
    {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (T : Finset ℕ)
    (hT : ∀ q ∈ T, 0 < q ∧ (q : ℝ) ≤ N) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ T ×ˢ retainedLabelCarrier
      (SieveModel.markedCoefficients e N (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN))).support) :
    (P.card : ℝ) ≤ N ^ (2 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)
  have hTcard := positive_nat_finset_card_le T hN0.le hT
  have haux := retainedLabelCarrier_card_le e hN1
  calc
    _ ≤ (T.card : ℝ) *
        (retainedLabelCarrier (SieveModel.markedCoefficients e N hN1).support).card := by
      exact_mod_cast (card_le_card hP).trans_eq (card_product _ _)
    _ ≤ N * N ^ (2 * δ) := mul_le_mul hTcard haux (Nat.cast_nonneg _) hN0.le
    _ = N ^ (1 + 2 * δ) := by rw [Real.rpow_add hN0, Real.rpow_one]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num [δ])).trans_eq (Real.rpow_natCast N 2)

theorem hb_short_interval_l1_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B Y M : ℕ} (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ v ∈ Icc 1 (Y / M), ‖(hbBoxRight U j box selection v : ℂ)‖) ≤
      ((Y : ℝ) / M) * N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hY3 : (Y : ℝ) ≤ N ^ (3 : ℕ) := hYN.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_natCast N 3))
  calc
    _ ≤ ∑ _v ∈ Icc 1 (Y / M), N ^ (2 / (10 : ℝ) ^ 18) := by
      apply sum_le_sum
      intro v hv
      exact hb_right_plain_uniform_M0 hN hB hBN U j hj hj4 box hbox selection v (mem_Icc.mp hv).1
        ((show (v : ℝ) ≤ Y by exact_mod_cast ((mem_Icc.mp hv).2.trans (Nat.div_le_self _ _))).trans hY3)
    _ = (Y / M : ℕ) * N ^ (2 / (10 : ℝ) ^ 18) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)

theorem hb_short_interval_l1_square_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    {B Y M : ℕ} (hM : 0 < M) (hB : 0 < B) (hBN : (B : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18))
    (hYN : (Y : ℝ) ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18)) (U j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (hbox : box ∈ factorBoxVectors (HeathBrown.factors U j).length B)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) :
    (∑ v ∈ Icc 1 (Y / M), ‖(hbBoxRight U j box selection v : ℂ)‖) ≤ N ^ (2 : ℕ) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  apply (hb_short_interval_l1_M0 hN hB hBN hYN U j hj hj4 box hbox selection).trans
  calc
    _ ≤ N ^ (1 + 1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right ((div_le_self (Nat.cast_nonneg Y) hMr).trans hYN) (by positivity)
    _ = N ^ (1 + 3 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_natCast N 2)

end
end Erdos287.ClassicalDI.TypeI
