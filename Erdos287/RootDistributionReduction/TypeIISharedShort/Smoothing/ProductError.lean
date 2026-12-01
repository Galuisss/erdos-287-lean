import Erdos287.RootDistributionReduction.TypeIISharedShort.Smoothing.Counts
import Erdos287.RootDistributionReduction.ModerateTypeI.LongCutoffCount
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset

theorem typeIIShared_product_error_sum (r : ℕ) {w : ℝ} (hw : 0 < w)
    (L R : ℕ) (U : Finset ℕ) {v : ℕ} (hv : 0 < v) :
    ∑ u ∈ U, |typeILongError r w L R (u * v)| ≤ 2 * (w + 1) / (v : ℝ) + 2 := by
  classical
  let B := U.filter fun u => typeILongError r w L R (u * v) ≠ 0
  let T := (U.filter fun u => L < u * v ∧ u * v ≤ L + ⌈w⌉₊) ∪
    (U.filter fun u => R - ⌈w⌉₊ < u * v ∧ u * v ≤ R)
  have hsub : B ⊆ T := by
    intro u hu
    have hu' := mem_filter.mp hu
    have hs := typeILongError_support r hw L R (u * v) hu'.2
    rcases mem_union.mp hs with hs | hs
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hu'.1, mem_Ioc.mp hs⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hu'.1, mem_Ioc.mp hs⟩))
  have hc : B.card ≤ 2 * (⌈w⌉₊ / v + 1) :=
    (card_le_card hsub).trans (typeIIShared_two_product_strips_card U hv L R ⌈w⌉₊)
  calc
    _ = ∑ u ∈ B, |typeILongError r w L R (u * v)| := by
      symm
      apply sum_subset (filter_subset _ _)
      intro u hu hnot
      have hz : typeILongError r w L R (u * v) = 0 := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨hu, hn⟩)
      rw [hz, abs_zero]
    _ ≤ (B.card : ℝ) := by
      simpa using sum_le_sum (fun u (_hu : u ∈ B) => abs_typeILongError_le r w L R (u * v))
    _ ≤ ((2 * (⌈w⌉₊ / v + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = 2 * (((⌈w⌉₊ / v : ℕ) : ℝ) + 1) := by push_cast; rfl
    _ ≤ 2 * ((⌈w⌉₊ : ℝ) / v + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl) (by norm_num)
    _ ≤ 2 * ((w + 1) / (v : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hw.le).le (Nat.cast_nonneg _)) le_rfl)
        (by norm_num)
    _ = _ := by ring

theorem typeIIShared_product_error_mass (r : ℕ) {w : ℝ} (hw : 0 < w)
    (L R : ℕ) (U V : Finset ℕ) {B : ℕ} (hB : 1 ≤ B) (hV : V ⊆ Icc 1 B) :
    (∑ v ∈ V, ∑ u ∈ U, |typeILongError r w L R (u * v)|) ≤
      2 * (w + 1) * (1 + Real.log B) + 2 * B := by
  have hi : (∑ v ∈ V, (1 : ℝ) / v) ≤ 1 + Real.log B := by
    calc
      _ ≤ ∑ v ∈ Icc 1 B, (1 : ℝ) / v :=
        sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => by positivity)
      _ = (harmonic B : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ _ := by
        have hh := harmonic_floor_le_one_add_log (B : ℝ) (by exact_mod_cast hB)
        simpa only [Nat.floor_natCast] using hh
  have hcN : V.card ≤ B := by simpa using card_le_card hV
  have hc : (V.card : ℝ) ≤ B := by exact_mod_cast hcN
  calc
    _ ≤ ∑ v ∈ V, (2 * (w + 1) / (v : ℝ) + 2) := by
      apply sum_le_sum
      intro v hv
      exact typeIIShared_product_error_sum r hw L R U (mem_Icc.mp (hV hv)).1
    _ = 2 * (w + 1) * (∑ v ∈ V, (1 : ℝ) / v) + 2 * V.card := by
      rw [sum_add_distrib]
      simp only [div_eq_mul_inv, mul_sum, one_mul, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
      (mul_le_mul_of_nonneg_left hc (by norm_num))

end
end Erdos287.PairPrimeMoment
