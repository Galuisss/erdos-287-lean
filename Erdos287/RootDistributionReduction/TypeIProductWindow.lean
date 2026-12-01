import Erdos287.RootDistributionReduction.TypeIBoxInterval

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem Ioc_filter_product (L R X Y v : ℕ) (hv : 0 < v) :
    (Ioc L R).filter (fun u ↦ u * v ∈ Ioc X Y) =
      Ioc (max L (X / v)) (min R (Y / v)) := by
  ext u
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  rw [Nat.div_lt_iff_lt_mul hv, Nat.le_div_iff_mul_le hv]
  tauto

/-- The original sharp product window is retained exactly, including both
dyadic endpoints of the selected HB long factor. -/
theorem hb_typeI_product_window_bound {σ : ℝ} {block j : ℕ} (hj : 1 ≤ j)
    (box : Fin (HeathBrown.factors (dyadicHBCutoff block) j).length → ℕ)
    (hI : hbBoxTypeI σ block j box) (q c v L R X Y : ℕ) [NeZero q]
    (hc : c.Coprime q) (hv : 0 < v) (hL : 1 ≤ L) :
    |∑ u ∈ Ioc L R, if u * v ∈ Ioc X Y then
      hbBoxLeft (dyadicHBCutoff block) j box (hbBoxOuterSelection σ block j box) u *
        typeIResidueTest q c v (u : ℤ) else 0| ≤ 4 * (1 + Real.log R) := by
  classical
  rw [← sum_filter, Ioc_filter_product L R X Y v hv]
  apply (hb_typeI_box_discrepancy_bound hj box hI q c v _ _ hc (hL.trans (le_max_left _ _))).trans
  have hlog : Real.log (min R (Y / v) : ℕ) ≤ Real.log R := by
    by_cases hz : min R (Y / v) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg R
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast min_le_left R (Y / v))
  linarith

end

end Erdos287.PairPrimeMoment
