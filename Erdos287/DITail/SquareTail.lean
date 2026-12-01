import Mathlib.Analysis.PSeries

namespace Erdos287.DITail

noncomputable section
open Finset

/-- The signed square-reciprocal tail, proved by grouping its two signs. -/
theorem square_reciprocal_tail (H : ℕ) (hH : 0 < H) :
    (∑' h : {h : ℤ // H < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) ≤ 2 / H := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
  intro S
  let M := max H (S.sup (fun h ↦ h.val.natAbs))
  have hmaps : ∀ h ∈ S, h.val.natAbs ∈ Ioc H M := by
    intro h hh
    exact mem_Ioc.mpr ⟨h.property, (le_sup (f := fun h ↦ h.val.natAbs) hh).trans (le_max_right _ _)⟩
  have hfiber (n : ℕ) : (S.filter (fun h ↦ h.val.natAbs = n)).card ≤ 2 := by
    calc
      _ ≤ ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card := by
        apply card_le_card_of_injOn (fun h ↦ h.val)
        · intro h hh
          have hab := (mem_filter.mp hh).2
          have he : h.val.natAbs = ((n : ℤ)).natAbs := by simpa using hab
          rcases Int.natAbs_eq_natAbs_iff.mp he with he | he <;> simp [he]
        · exact fun _ _ _ _ hh ↦ Subtype.ext hh
      _ ≤ 2 := card_le_two
  calc
    _ = ∑ h ∈ S, ((h.val.natAbs : ℝ) ^ 2)⁻¹ := by
      apply sum_congr rfl
      intro h hh
      simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    _ = ∑ n ∈ Ioc H M, ∑ _h ∈ S with _h.val.natAbs = n, ((n : ℝ) ^ 2)⁻¹ :=
      (sum_fiberwise_of_maps_to' hmaps (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)).symm
    _ ≤ ∑ n ∈ Ioc H M, 2 * ((n : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro n hn
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber n) (by positivity)
    _ = 2 * (∑ n ∈ Ioc H M, ((n : ℝ) ^ 2)⁻¹) := (mul_sum _ _ _).symm
    _ ≤ 2 * ((H : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hH.ne' (le_max_left _ _)) (by norm_num)
    _ ≤ 2 / H := by
      rw [div_eq_mul_inv]
      nlinarith [show 0 ≤ (M : ℝ)⁻¹ by positivity]

/-- A real cutoff loses at most a factor two when its integer part is used. -/
theorem real_square_reciprocal_tail {T : ℝ} (hT : 2 ≤ T) :
    (∑' h : {h : ℤ // ⌊T⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) ≤ 4 / T := by
  have hfloor : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff T).mpr (by linarith)
  have hT0 : 0 < T := by linarith
  have hfloorR : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast hfloor
  have hhalf : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one T
    linarith
  calc
    _ ≤ 2 / (⌊T⌋₊ : ℝ) := square_reciprocal_tail _ hfloor
    _ ≤ 4 / T := by
      apply (div_le_div_iff₀ hfloorR hT0).mpr
      linarith

end

end Erdos287.DITail
