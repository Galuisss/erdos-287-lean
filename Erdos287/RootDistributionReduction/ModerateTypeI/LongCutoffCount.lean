import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoff

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

def typeILongError (r : ℕ) (w : ℝ) (L R u : ℕ) : ℝ :=
  (if L < u ∧ u ≤ R then 1 else 0) - typeILongCutoff r w L R u

theorem typeILongError_eq_zero_of_not_mem (r : ℕ) {w : ℝ} (hw : 0 < w)
    (L R u : ℕ) (hu : ¬(L < u ∧ u ≤ R)) : typeILongError r w L R u = 0 := by
  have hreal : ¬((L : ℝ) < u ∧ (u : ℝ) ≤ R) := by exact_mod_cast hu
  have hz : typeILongCutoff r w L R u = 0 := by
    by_cases hL : (u : ℝ) ≤ L
    · exact typeILongCutoff_zero_left r hw hL
    · exact typeILongCutoff_zero_right r hw (by
        exact (lt_of_not_ge (fun hR ↦ hreal ⟨lt_of_not_ge hL, hR⟩)).le)
  simp only [typeILongError, ite_eq_right hu, hz, sub_self]

theorem abs_typeILongError_le (r : ℕ) (w : ℝ) (L R u : ℕ) :
    |typeILongError r w L R u| ≤ 1 := by
  have hb := typeILongCutoff_bounds r w L R u
  unfold typeILongError
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem typeILongError_support (r : ℕ) {w : ℝ} (hw : 0 < w) (L R u : ℕ)
    (he : typeILongError r w L R u ≠ 0) :
    u ∈ Ioc L (L + ⌈w⌉₊) ∪ Ioc (R - ⌈w⌉₊) R := by
  have hI : L < u ∧ u ≤ R := by
    by_contra hn
    exact he (typeILongError_eq_zero_of_not_mem r hw L R u hn)
  have he' : (if (L : ℝ) < u ∧ (u : ℝ) ≤ R then (1 : ℝ) else 0) -
      typeILongCutoff r w L R u ≠ 0 := by
    simpa only [typeILongError, Nat.cast_lt, Nat.cast_le] using he
  have hb := typeILongCutoff_error_support r hw he'
  have hc : w ≤ (⌈w⌉₊ : ℝ) := Nat.le_ceil w
  rcases hb with hb | hb
  · apply mem_union_left
    apply mem_Ioc.mpr
    refine ⟨hI.1, ?_⟩
    have hu : (u : ℝ) ≤ (L : ℝ) + (⌈w⌉₊ : ℝ) := hb.2.trans (add_le_add le_rfl hc)
    exact_mod_cast hu
  · apply mem_union_right
    apply mem_Ioc.mpr
    refine ⟨?_, hI.2⟩
    have hu : (R : ℝ) - (⌈w⌉₊ : ℝ) < u := lt_of_le_of_lt (sub_le_sub_left hc _) hb.1
    have hu' : R < u + ⌈w⌉₊ := by exact_mod_cast (show (R : ℝ) < (u : ℝ) + (⌈w⌉₊ : ℝ) by linarith)
    omega

theorem typeILongError_sum_bound (r : ℕ) {w : ℝ} (hw : 0 < w)
    (L R : ℕ) (U : Finset ℕ) :
    ∑ u ∈ U, |typeILongError r w L R u| ≤ 2 * w + 2 := by
  classical
  let T := Ioc L (L + ⌈w⌉₊) ∪ Ioc (R - ⌈w⌉₊) R
  calc
    _ = ∑ u ∈ U.filter (fun u ↦ typeILongError r w L R u ≠ 0), |typeILongError r w L R u| := by
      symm
      apply sum_subset (filter_subset _ _)
      intro u hu hnot
      have hz : typeILongError r w L R u = 0 := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨hu, hn⟩)
      rw [hz, abs_zero]
    _ ≤ ∑ u ∈ U.filter (fun u ↦ typeILongError r w L R u ≠ 0), (1 : ℝ) :=
      sum_le_sum (fun u hu ↦ abs_typeILongError_le r w L R u)
    _ ≤ ∑ u ∈ T, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (by
      intro u hu
      exact typeILongError_support r hw L R u (mem_filter.mp hu).2) (by intros; norm_num)
    _ = (T.card : ℝ) := by simp
    _ ≤ ((Ioc L (L + ⌈w⌉₊)).card + (Ioc (R - ⌈w⌉₊) R).card : ℕ) := by
      exact_mod_cast card_union_le _ _
    _ ≤ (2 * ⌈w⌉₊ : ℕ) := by
      exact_mod_cast (show (Ioc L (L + ⌈w⌉₊)).card + (Ioc (R - ⌈w⌉₊) R).card ≤ 2 * ⌈w⌉₊ by
        simp only [Nat.card_Ioc]
        omega)
    _ ≤ 2 * w + 2 := by
      have hc := Nat.ceil_lt_add_one hw.le
      push_cast
      linarith

end

end Erdos287.PairPrimeMoment
