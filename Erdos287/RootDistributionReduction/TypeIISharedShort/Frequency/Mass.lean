import Erdos287.RootDistributionReduction.TypeIISharedShort.Overlap.FiniteReindex
import Erdos287.RootDistributionReduction.PrefixZeroMode.HBRawUniform

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_pair_family_mass {ι : Type*} [Fintype ι]
    (C : ι → ℂ) (V : Finset ℕ) (β : ℕ → ℂ) :
    (∑ i, ∑ z, ∑ m ∈ V, ∑ n ∈ V, (‖C i‖ * ‖C z‖) * (‖β m‖ * ‖β n‖)) =
      (∑ i, ‖C i‖) ^ 2 * (∑ m ∈ V, ‖β m‖) ^ 2 := by
  simp only [← mul_sum, ← sum_mul]
  ring

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem typeIIShared_hb_short_norm_mass_M26 {k : ℕ} (hk : k ≤ 7) (U j a : ℕ)
    (box : Fin (HeathBrown.factors U j).length → ℕ)
    (selection : Finset (Fin (HeathBrown.factors U j).length)) (e : Fin (k + 1) ≃ ↥(selectionᶜ))
    (hmax : ∀ i, box (e i).val ≤ box (e 0).val) {N V : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hVupper : V ≤ Real.exp (Real.log N / 3))
    (hprod : (∏ i, (2 : ℝ) ^ box (e i).val) ≤ 2 * V)
    (D : Finset ℕ) (hD : ∀ n ∈ D, 0 < n ∧ (n : ℝ) ≤ N ^ (3 : ℕ))
    (hcard : (D.card : ℝ) ≤ N ^ (3 : ℕ)) :
    (∑ n ∈ D, ‖hbRawShortColumn U j a box selection n‖) ≤ N ^ (4 : ℕ) := by
  have hN0 := pos_of_M26_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le hN).le
  calc
    _ ≤ ∑ _n ∈ D, N ^ (2 / (10 : ℝ) ^ 18) :=
      sum_le_sum fun n hn => hbRawShortColumn_uniform_M26 hk U j a box selection e hmax hN
        hVupper hprod n (hD n hn).1 (hD n hn).2
    _ = (D.card : ℝ) * N ^ (2 / (10 : ℝ) ^ 18) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ N ^ (3 : ℕ) * N ^ (2 / (10 : ℝ) ^ 18) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hN0.le _)
    _ = N ^ (3 + 2 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0]
      norm_num
    _ ≤ N ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = _ := Real.rpow_natCast N 4

end
end Erdos287.PairPrimeMoment
