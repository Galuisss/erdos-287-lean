import Erdos287.ClassicalDI.SharedShort.Deletion.FixedLoss

namespace Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
noncomputable section
open PairPrimeMoment Deletion
attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem remainder_fixed_slope_factor_budget_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (j : Fin sieveDimension) :
    224 * (A.primeSlopes j : ℝ) ≤ Real.exp ((Real.log N) ^ (1 / 1000 : ℝ)) := by
  have hAj : (A.primeSlopes j : ℝ) ≤ A.modulus := by
    exact_mod_cast Nat.le_of_dvd A.modulus_pos (A.primeSlopes_dvd_modulus j)
  have hW : (1 : ℝ) ≤ SieveModel.modulus A := by exact_mod_cast SieveModel.modulus_pos A
  have hk : (1 : ℝ) ≤ sieveDimension := by exact_mod_cast sieveDimension_pos
  have hraw : 224 * (A.primeSlopes j : ℝ) ≤
      (10 : ℝ) ^ 100 * A.modulus * SieveModel.modulus A * sieveDimension := by
    calc
      _ ≤ (10 : ℝ) ^ 100 * A.modulus :=
        mul_le_mul (by norm_num) hAj (by positivity) (by positivity)
      _ = (10 : ℝ) ^ 100 * A.modulus * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  apply (hraw.trans (le_self_pow₀ (Dispersion.fixedTemplateBase_one_le A)
    (by decide : (1000 : ℕ) ≠ 0))).trans
  exact Real.le_exp_of_log_le (Dispersion.fixedTemplateScale_log_bound A hD hN)

theorem remainder_hb_fixed_loss_decay_M0 (A : IntegerTemplate sieveDimension)
    (hD : A.modulus ≤ 2 ^ (sieveDimension ^ 10)) {N x : ℝ}
    (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hNx : N ≤ x)
    (hx : x ≤ N ^ (1 + 2 * IntervalMean.v)) (j : Fin sieveDimension) :
    (224 * (A.primeSlopes j : ℝ)) * (2 + Real.log N) ^ (16 : ℕ) *
        Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) ≤
      Real.exp (-((Real.log x) ^ (1 / 16 : ℝ)) / 16) := by
  let t := (Real.log N) ^ (1 / 1000 : ℝ)
  have hpoly := typeIIShared_hb_short_polylog_budget_M26 (Threshold.legacy_quarter_le hN)
  have hfactor := mul_le_mul (remainder_fixed_slope_factor_budget_M0 A hD hN j) hpoly (by positivity) (by positivity)
  have hdec := typeIIShared_overlap_exp_budget (deletion_log_scale_M26 (Threshold.legacy_quarter_le hN))
  rw [← Real.exp_add] at hdec
  have hlinear := Real.exp_le_exp.mp hdec
  have hp := inner_log_power_le_three_halves hN hNx hx
  calc
    _ ≤ (Real.exp t * Real.exp t) * Real.exp (-((Real.log N) ^ (1 / 16 : ℝ)) / 8) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
    _ = Real.exp (2 * t - ((Real.log N) ^ (1 / 16 : ℝ)) / 8) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [t]; linarith)

end
end Erdos287.ClassicalDI.SharedShort.Mobius.Remainder
