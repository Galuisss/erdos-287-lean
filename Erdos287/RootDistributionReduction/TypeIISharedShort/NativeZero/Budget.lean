import Erdos287.RootDistributionReduction.RegularBudgets
import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_native_zero_budget_M26 {N D C b R V Vr Y : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hV : 0 ≤ V) (hVr0 : 0 ≤ Vr) (hY : 0 ≤ Y)
    (hbN : b ≤ N ^ DITail.omega) (hDR : D ≤ b * R) (hCRV : C ≤ b * R * V)
    (hVr : Vr ≤ b * V) :
    100 * C * D * (N ^ DITail.omega) ^ 2 * (N ^ (2 * DITail.omega) * Vr * Y) ≤
      N ^ (8 * DITail.omega) * R ^ 2 * V ^ 2 * Y := by
  have hN0 := pos_of_M26_quarter_le hN
  have h100 : (100 : ℝ) ≤ N ^ DITail.omega := by
    have hp := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
    simp only [pow_one] at hp
    exact (show (100 : ℝ) ≤ 100 * Real.log N by
      linarith only [one_le_log_of_M26_quarter_le hN]).trans hp
  have hb3 : b ^ (3 : ℕ) ≤ (N ^ DITail.omega) ^ (3 : ℕ) := pow_le_pow_left₀ hb hbN 3
  calc
    _ ≤ 100 * (b * R * V) * (b * R) * (N ^ DITail.omega) ^ 2 *
        (N ^ (2 * DITail.omega) * (b * V) * Y) := by gcongr
    _ = (100 * b ^ 3 * (N ^ DITail.omega) ^ 2 * N ^ (2 * DITail.omega)) *
        (R ^ 2 * V ^ 2 * Y) := by ring
    _ ≤ (N ^ DITail.omega * (N ^ DITail.omega) ^ 3 * (N ^ DITail.omega) ^ 2 *
        N ^ (2 * DITail.omega)) * (R ^ 2 * V ^ 2 * Y) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_mul_natCast hN0.le,
        ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      have he : DITail.omega + DITail.omega * (3 : ℕ) + DITail.omega * (2 : ℕ) + 2 * DITail.omega =
          8 * DITail.omega := by norm_num; ring
      rw [he]
      ring

end
end Erdos287.PairPrimeMoment
