import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def carrierFourierModulus (N : ℝ) : ℕ := ⌊N ^ (3 : ℕ)⌋₊ + 1

theorem carrierFourierModulus_pos (N : ℝ) : 0 < carrierFourierModulus N := by
  unfold carrierFourierModulus
  omega

instance (N : ℝ) : NeZero (carrierFourierModulus N) := ⟨(carrierFourierModulus_pos N).ne'⟩

def carrierFourierWeight (N : ℝ) (m : ZMod (carrierFourierModulus N)) : ℝ :=
  (3 + 2 * Real.log (carrierFourierModulus N)) * intervalFrequencyEnvelope (carrierFourierModulus N) (-m)

theorem carrierFourier_lt {N : ℝ} {r : ℕ} (hr : (r : ℝ) ≤ N ^ (3 : ℕ)) : r < carrierFourierModulus N :=
  Nat.lt_succ_of_le (Nat.le_floor hr)

theorem carrierFourierWeight_nonneg (N : ℝ) (m : ZMod (carrierFourierModulus N)) : 0 ≤ carrierFourierWeight N m := by
  have hq1 : (1 : ℝ) ≤ carrierFourierModulus N := by exact_mod_cast carrierFourierModulus_pos N
  unfold carrierFourierWeight
  exact mul_nonneg (by have hl := Real.log_nonneg hq1; linarith only [hl]) (intervalFrequencyEnvelope_nonneg _)

attribute [local irreducible] sieveDimension M26

theorem carrierFourier_log_budget_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    3 + 2 * Real.log (carrierFourierModulus N) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hN3 : (1 : ℝ) ≤ N ^ (3 : ℕ) := one_le_pow₀ hN1
  have hq0 : (0 : ℝ) < carrierFourierModulus N := by exact_mod_cast carrierFourierModulus_pos N
  have hq : (carrierFourierModulus N : ℝ) ≤ 2 * N ^ (3 : ℕ) := by
    have hf := Nat.floor_le (pow_nonneg hN0.le (3 : ℕ))
    change ((⌊N ^ (3 : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [hf, hN3]
  have hl := Real.log_le_log hq0 hq
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 3 hN0.ne'), Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  apply le_trans _ (regular_polylog_budget_M26 hN (by norm_num : (1 : ℕ) ≤ 10 ^ 20))
  simp only [pow_one]
  linarith only [hl, hlog2, one_le_log_of_M26_quarter_le hN]

theorem carrierFourier_envelope_l1_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ m : ZMod (carrierFourierModulus N), intervalFrequencyEnvelope (carrierFourierModulus N) (-m)) ≤
      N ^ (1 / (10 : ℝ) ^ 18) :=
  neg_intervalFrequencyEnvelope_l1.trans (carrierFourier_log_budget_M26 hN)

theorem carrierFourierWeight_l1_M26 {N : ℝ} (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (∑ m : ZMod (carrierFourierModulus N), carrierFourierWeight N m) ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hq1 : (1 : ℝ) ≤ carrierFourierModulus N := by exact_mod_cast carrierFourierModulus_pos N
  have hc : 0 ≤ 3 + 2 * Real.log (carrierFourierModulus N) := by
    have hl := Real.log_nonneg hq1
    linarith only [hl]
  unfold carrierFourierWeight
  rw [← mul_sum]
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul (carrierFourier_log_budget_M26 hN) (carrierFourier_envelope_l1_M26 hN)
        (sum_nonneg (fun m hm ↦ intervalFrequencyEnvelope_nonneg _)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

end

end Erdos287.PairPrimeMoment
