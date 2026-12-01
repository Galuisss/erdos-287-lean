import Erdos287.RootDistributionReduction.TypeIISharedShort.Profile.TranslatedFourier
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.PairPrimeMoment

noncomputable section

attribute [local irreducible] sieveDimension M26

theorem typeIIShared_translation_bound {a J M n : ℝ}
    (hJ : 1 ≤ J) (hM : 0 < M) (hn : 1 ≤ n) (ha : 4 * |a| ≤ M) :
    |a / (J * M * n)| ≤ 1 / 4 := by
  have hden : M ≤ J * M * n := by
    calc
      _ = M * 1 := by ring
      _ ≤ M * (J * n) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hJ hn) hM.le
      _ = _ := by ring
  rw [abs_div, abs_of_pos (hM.trans_le hden)]
  apply (div_le_iff₀ (hM.trans_le hden)).mpr
  linarith only [ha, hden]

theorem typeIIShared_small_phase_argument {a J M n q h : ℝ}
    (hJ : 0 < J) (hM : 0 < M) (hn : 0 < n) (hq : 0 < q) :
    typeIISharedExp ((a / (J * M * n)) * (M * (h / q))) =
      typeIISharedExp (h * a / (J * q * n)) := by
  congr 1
  field_simp <;> ring

theorem typeIIShared_translated_height {M Cmin C Smin s : ℝ}
    (hM : 0 ≤ M) (hCmin : 0 < Cmin) (hSmin : 0 < Smin)
    (hC : Cmin ≤ C) (hs : Smin ≤ s) :
    6 * M / (C * s) ≤ 6 * M / (Cmin * Smin) := by
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hCmin hSmin)
    (mul_le_mul hC hs hSmin.le (hCmin.trans_le hC).le)

theorem typeIIShared_translation_bound_M26 {N a J M n : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hM : N ^ (1 / 4 : ℝ) ≤ M) (ha : |a| ≤ N ^ (2 / (10 : ℝ) ^ 18)) :
    |a / (J * M * n)| ≤ 1 / 4 := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  have hfour : (4 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have hp := regular_polylog_budget_M26 hN (J := 1) (by norm_num)
    simp only [pow_one] at hp
    exact (show (4 : ℝ) ≤ 100 * Real.log N by linarith only [one_le_log_of_M26_quarter_le hN]).trans hp
  apply typeIIShared_translation_bound hJ ((Real.rpow_pos_of_pos hN0 _).trans_le hM) hn
  calc
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (2 / (10 : ℝ) ^ 18) :=
      mul_le_mul hfour ha (abs_nonneg a) (by positivity)
    _ = N ^ (3 / (10 : ℝ) ^ 18) := by rw [← Real.rpow_add hN0]; congr 1; ring
    _ ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ ≤ _ := hM

end
end Erdos287.PairPrimeMoment
