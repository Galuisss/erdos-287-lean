import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawShortBounds
import Erdos287.RootDistributionReduction.RegularBudgets
import Erdos287.DivisorPointwise.Powers

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem hbRawShortColumn_uniform_M26 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (n : ℕ) (hn : 0 < n) (hnN : (n : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖hbRawShortColumn U j a box selection n‖ ≤ N ^ (2 / (10 : ℝ) ^ 18) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv : 6 ≤ Real.log N := by
    apply (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ)).trans
    exact two_pow_le_log_of_M26_quarter_le (by have hh := threshold_exponent_ge_1024; omega) hN
  have hlog : (2 + Real.log N) ^ (8 : ℕ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
    have he : 2 + Real.log N ≤ 100 * Real.log N := by linarith only [hv]
    calc
      _ ≤ (100 * Real.log N) ^ (8 : ℕ) := pow_le_pow_left₀ (by linarith only [hv]) he _
      _ ≤ _ := regular_polylog_budget_M26 hN (by norm_num : 8 ≤ 10 ^ 20)
  have hdiv := divisor_pow_le_tiny_rpow_M26 hN hn hnN
    ((by norm_num : 8 ≤ 26).trans sieveDimension_ge_26)
  calc
    _ ≤ (2 + Real.log N) ^ (8 : ℕ) * (n.divisors.card : ℝ) ^ (8 : ℕ) :=
      hbRawShortColumn_divisor_envelope hk U j a box selection e hmax hv hVupper hprod n hn
    _ ≤ N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 / (10 : ℝ) ^ 18) :=
      mul_le_mul hlog hdiv (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (pos_of_M26_quarter_le hN)]; congr 1; ring

end

end Erdos287.PairPrimeMoment
