import Erdos287.RootDistributionReduction.TypeILogInterval
import Erdos287.RootDistributionReduction.TypeIFactors

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem Ioc_filter_dyadic (L R b : ℕ) :
    (Ioc L R).filter (fun u ↦ u ∈ Ico (2 ^ b) (2 ^ (b + 1))) =
      Ioc (max L (2 ^ b - 1)) (min R (2 ^ (b + 1) - 1)) := by
  ext u
  simp only [mem_filter, mem_Ioc, mem_Ico, max_lt_iff, le_min_iff]
  have h₁ : 0 < (2 : ℕ) ^ b := by positivity
  have h₂ : 0 < (2 : ℕ) ^ (b + 1) := by positivity
  omega

theorem dyadic_typeI_discrepancy_bound {U j : ℕ} (hj : 1 ≤ j)
    (i : Fin (HeathBrown.factors U j).length) (hi : j ≤ i.val)
    (b q c v L R : ℕ) [NeZero q] (hc : c.Coprime q) (hL : 1 ≤ L) :
    |∑ u ∈ Ioc L R, dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] b u *
      typeIResidueTest q c v (u : ℤ)| ≤ 4 * (1 + Real.log R) := by
  classical
  let lo := max L (2 ^ b - 1)
  let hi' := min R (2 ^ (b + 1) - 1)
  have heq : (∑ u ∈ Ioc L R, dyadicArithmeticFactor (HeathBrown.factors U j)[i.val] b u *
      typeIResidueTest q c v (u : ℤ)) =
      ∑ u ∈ Ioc lo hi', (if i.val = j + (j - 1) then Real.log u else 1) * typeIResidueTest q c v (u : ℤ) := by
    rw [← Ioc_filter_dyadic L R b, sum_filter]
    apply sum_congr rfl
    intro u hu
    rw [hb_typeI_factor_apply hj i hi b u (by have hh := (mem_Ioc.mp hu).1; omega)]
    split_ifs <;> simp only [zero_mul]
  rw [heq]
  have hlo : 1 ≤ lo := hL.trans (le_max_left _ _)
  by_cases horder : lo ≤ hi'
  · have hhiR : hi' ≤ R := min_le_left _ _
    have hhi0 : (0 : ℝ) < hi' := by exact_mod_cast (show 0 < hi' by omega)
    have hlog : Real.log hi' ≤ Real.log R := Real.log_le_log hhi0 (by exact_mod_cast hhiR)
    by_cases hlast : i.val = j + (j - 1)
    · simp only [ite_eq_left hlast]
      have hs : (∑ u ∈ Ioc lo hi', Real.log u * typeIResidueTest q c v (u : ℤ)) =
          ∑ u ∈ Ioc lo hi', typeIResidueTest q c v (u : ℤ) * Real.log u := by
        apply sum_congr rfl; intro u hu; ring
      rw [hs]
      exact (typeIResidueTest_log_bound q c v hc lo hi' hlo horder).trans (by linarith)
    · simp only [ite_eq_right hlast, one_mul]
      exact (typeIResidueTest_prefix_bound q c v hc lo hi' horder).trans
        (by linarith [Real.log_natCast_nonneg R])
  · have hempty : Ioc lo hi' = ∅ := Ioc_eq_empty_of_le (by omega)
    rw [hempty, sum_empty, abs_zero]
    linarith [Real.log_natCast_nonneg R]

/-- Every selected Type I HB long column, with its original dyadic cutoff. -/
theorem hb_typeI_box_discrepancy_bound {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (q c v L R : ℕ) [NeZero q] (hc : c.Coprime q) (hL : 1 ≤ L) :
    |∑ u ∈ Ioc L R,
      hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u *
        typeIResidueTest q c v (u : ℤ)| ≤ 4 * (1 + Real.log R) := by
  obtain ⟨i, hi, hσ, heq⟩ := hb_typeI_outer_factor hj box hI
  rw [← hb_nonMoebius_factor (dyadicHBCutoff block) j hj i hi] at heq
  simp_rw [heq]
  exact dyadic_typeI_discrepancy_bound hj i hi (box i) q c v L R hc hL

end

end Erdos287.PairPrimeMoment
