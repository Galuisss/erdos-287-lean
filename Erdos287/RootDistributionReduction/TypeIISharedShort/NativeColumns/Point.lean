import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawUniform
import Erdos287.DITail.Physical

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIIShared_hb_short_point_M26 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (n : ℕ) (hn : 0 < n) (hnN : (n : ℝ) ≤ N ^ (3 : ℕ)) :
    ‖hbRawShortColumn U j a box selection n‖ ≤ N ^ DITail.omega := by
  have hN0 := pos_of_M26_quarter_le hN
  have hv : 6 ≤ Real.log N := by linarith only [log_scale_lower_M26 hN]
  have hlog : (2 + Real.log N) ^ (16 : ℕ) ≤ N ^ DITail.omega := by
    apply (pow_le_pow_left₀ (by linarith only [hv] : 0 ≤ 2 + Real.log N)
      (by linarith only [hv] : 2 + Real.log N ≤ 100 * Real.log N) 16).trans
    exact regular_polylog_budget_M26 hN (by norm_num : 16 ≤ 10 ^ 20)
  have hdiv : (n.divisors.card : ℝ) ^ (16 : ℕ) ≤ N ^ DITail.omega :=
    divisor_pow_le_tiny_rpow_M26 hN hn hnN ((by norm_num : 16 ≤ 26).trans sieveDimension_ge_26)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hN0.le _)).mp
  calc
    _ ≤ ((2 + Real.log N) ^ (8 : ℕ) * (n.divisors.card : ℝ) ^ (8 : ℕ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (hbRawShortColumn_divisor_envelope hk U j a box selection e hmax hv hVupper hprod n hn) 2
    _ = (2 + Real.log N) ^ (16 : ℕ) * (n.divisors.card : ℝ) ^ (16 : ℕ) := by ring
    _ ≤ N ^ DITail.omega * N ^ DITail.omega := mul_le_mul hlog hdiv (by positivity) (by positivity)
    _ = _ := (pow_two _).symm

end
end Erdos287.PairPrimeMoment
