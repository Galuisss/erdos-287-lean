import Erdos287.RootDistributionReduction.RegularBudgets
import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_second_tail_payment_M26 {N E V Y Q : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hV0 : 0 ≤ V) (hV : V ≤ N ^ (3 : ℕ)) (hY0 : 0 ≤ Y) (hY : Y ≤ N ^ (3 : ℕ))
    (hQ : 1 ≤ Q) (hE : E ≤ N ^ (10 * DITail.omega) * (V ^ 2 * Y ^ 2 / Q ^ 2)) :
    N ^ (-90 : ℝ) * Real.sqrt E ≤ N ^ (-80 : ℝ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hpoly : V ^ 2 * Y ^ 2 ≤ N ^ (12 : ℕ) := by
    calc
      _ ≤ (N ^ (3 : ℕ)) ^ 2 * (N ^ (3 : ℕ)) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hV0 hV 2) (pow_le_pow_left₀ hY0 hY 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hfrac : V ^ 2 * Y ^ 2 / Q ^ 2 ≤ N ^ (12 : ℕ) :=
    (div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (one_le_pow₀ hQ)).trans hpoly
  have hE' : E ≤ N ^ (20 : ℕ) := by
    calc
      E ≤ N ^ (10 * DITail.omega) * N ^ (12 : ℕ) :=
        hE.trans (mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hN0.le _))
      _ = N ^ (10 * DITail.omega + 12 : ℝ) := by
        rw [← Real.rpow_natCast N 12, ← Real.rpow_add hN0]
        norm_num
      _ ≤ N ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [DITail.omega])
      _ = _ := Real.rpow_natCast N 20
  have hsqrt : Real.sqrt E ≤ N ^ (10 : ℕ) := by
    apply (Real.sqrt_le_sqrt hE').trans_eq
    rw [show N ^ (20 : ℕ) = (N ^ (10 : ℕ)) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hN0.le _)]
  calc
    _ ≤ N ^ (-90 : ℝ) * N ^ (10 : ℕ) :=
      mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hN0.le _)
    _ = _ := by rw [← Real.rpow_natCast N 10, ← Real.rpow_add hN0]; norm_num

end
end Erdos287.PairPrimeMoment
