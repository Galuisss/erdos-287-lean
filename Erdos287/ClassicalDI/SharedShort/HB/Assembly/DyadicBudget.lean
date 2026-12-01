import Erdos287.ClassicalDI.SharedShort.HB.Assembly.Decay
import Erdos287.ClassicalDI.GammaCount.Finite
import Erdos287.RootDistributionReduction.TypeIISharedShort.Zero.HBEnergyBudget

namespace Erdos287.ClassicalDI.SharedShort.HB
noncomputable section
open Finset PairPrimeMoment Erdos287.FactorableUpper
open scoped Classical
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem dyadic_card_polylog_M0 {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (C : Finset ℕ) (hC : ∀ m ∈ C, (m : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices C).card : ℝ) ≤ 100 * Real.log N := by
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have hNpow : N ≤ N ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast N 10]
    exact (Real.rpow_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hh := dyadicCount_budget_M26 ((Threshold.legacy_quarter_le hN).trans hNpow)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hc : ((dyadicSlices C).card : ℝ) ≤ Erdos287.FactorableUpper.dyadicCount (N ^ (10 : ℕ)) := by
    exact_mod_cast GammaCount.dyadicSlices_card_le_count C hC
  have hv := Real.log_nonneg hN1
  exact (hc.trans hh).trans (by nlinarith only [hv])

theorem triple_dyadic_card_common_scale_M0 {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (C U V : Finset ℕ)
    (hC : ∀ m ∈ C, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hU : ∀ m ∈ U, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hV : ∀ m ∈ V, (m : ℝ) ≤ N ^ (10 : ℕ)) :
    ((dyadicSlices C).card : ℝ) * (dyadicSlices U).card * (dyadicSlices V).card ≤
      Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  calc
    _ ≤ (100 * Real.log N) * (100 * Real.log N) * (100 * Real.log N) := by
      gcongr
      · exact dyadic_card_polylog_M0 hN C hC
      · exact dyadic_card_polylog_M0 hN U hU
      · exact dyadic_card_polylog_M0 hN V hV
    _ = (100 * Real.log N) ^ (3 : ℕ) := by ring
    _ ≤ (100 * Real.log N) ^ (65552 : ℕ) :=
      pow_le_pow_right₀ (by linarith only [hv]) (by decide)
    _ ≤ _ := typeIIShared_hb_log_energy_budget_M26 (Threshold.legacy_quarter_le hN)

theorem dyadic_decay_M0 {N x : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) :
    Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) *
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) ≤
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80) := by
  have hlogN0 : 0 ≤ Real.log N := by have := Threshold.one_le_log_of_quarter_le hN; linarith
  have hlog := Real.log_le_log (Threshold.pos_of_quarter_le hN) hNx
  have ht := Real.rpow_le_rpow hlogN0 hlog (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  have ht0 := Real.rpow_nonneg (hlogN0.trans hlog) (1 / 1000 : ℝ)
  have hc := common_scale_small (deletion_log_scale_M26 (Threshold.legacy_quarter_le (hN.trans hNx)))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hc, ht, ht0])

/-- All original finite dyads are summed with their actual cardinalities. -/
theorem triple_dyadic_norm_bound_M0 {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x) (C U V : Finset ℕ)
    (hC : ∀ m ∈ C, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hU : ∀ m ∈ U, (m : ℝ) ≤ N ^ (10 : ℕ))
    (hV : ∀ m ∈ V, (m : ℝ) ≤ N ^ (10 : ℕ)) (F : ℕ → ℕ → ℕ → ℂ)
    (hF : ∀ c ∈ dyadicSlices C, ∀ a ∈ dyadicSlices U, ∀ b ∈ dyadicSlices V,
      ‖F c a b‖ ≤ x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40)) :
    ‖∑ c ∈ dyadicSlices C, ∑ a ∈ dyadicSlices U, ∑ b ∈ dyadicSlices V, F c a b‖ ≤
      x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 80) := by
  have hx0 := (Threshold.pos_of_quarter_le hN).trans_le hNx
  calc
    _ ≤ ∑ c ∈ dyadicSlices C, ∑ a ∈ dyadicSlices U, ∑ b ∈ dyadicSlices V, ‖F c a b‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun a ha => norm_sum_le _ _
    _ ≤ ∑ c ∈ dyadicSlices C, ∑ a ∈ dyadicSlices U, ∑ b ∈ dyadicSlices V,
        x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40) :=
      sum_le_sum fun c hc => sum_le_sum fun a ha => sum_le_sum fun b hb => hF c hc a ha b hb
    _ = (((dyadicSlices C).card : ℝ) * (dyadicSlices U).card * (dyadicSlices V).card) *
        (x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40)) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) *
        (x * Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40)) :=
      mul_le_mul_of_nonneg_right (triple_dyadic_card_common_scale_M0 hN C U V hC hU hV) (by positivity)
    _ = x * (Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) *
        Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 40)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_decay_M0 hN hNx) hx0.le

end
end Erdos287.ClassicalDI.SharedShort.HB
