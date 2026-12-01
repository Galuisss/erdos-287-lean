import Erdos287.RootDistributionReduction.CutoffFourierBudget
import Erdos287.DITail.SquareTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

theorem finite_square_reciprocal_tail (H : ℕ) (hH : 0 < H) (S : Finset ℤ)
    (hS : ∀ h ∈ S, H < h.natAbs) :
    (∑ h ∈ S, ((h : ℝ) ^ 2)⁻¹) ≤ 2 / H := by
  classical
  have hb : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  have hs := hb.subtype (fun h ↦ H < h.natAbs)
  calc
    _ = ∑ h ∈ S.subtype (fun h ↦ H < h.natAbs), ((h.val : ℝ) ^ 2)⁻¹ :=
      (sum_subtype_of_mem _ hS).symm
    _ ≤ ∑' h : {h : ℤ // H < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹ :=
      Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) hs
    _ ≤ _ := DITail.square_reciprocal_tail H hH

theorem finite_real_square_reciprocal_tail {T : ℝ} (hT : 2 ≤ T) (S : Finset ℤ)
    (hS : ∀ h ∈ S, T < |(h : ℝ)|) :
    (∑ h ∈ S, ((h : ℝ) ^ 2)⁻¹) ≤ 4 / T := by
  have hfloor : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff T).mpr (by linarith)
  have hT0 : 0 < T := by linarith
  have hfloorR : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast hfloor
  have hhalf : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one T
    linarith
  apply (finite_square_reciprocal_tail ⌊T⌋₊ (by omega) S ?_).trans
  · exact (div_le_div_iff₀ hfloorR hT0).mpr (by linarith)
  · intro h hh
    apply (Nat.floor_lt (by linarith : 0 ≤ T)).mpr
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hS h hh

theorem finite_square_reciprocal_nonzero (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ((h : ℝ) ^ 2)⁻¹) ≤ 4 := by
  classical
  let A := S.filter (fun h ↦ h.natAbs ≤ 1)
  let B := S.filter (fun h ↦ ¬h.natAbs ≤ 1)
  have hA : A ⊆ ({(1 : ℤ), -1} : Finset ℤ) := by
    intro h hh
    have ha := (mem_filter.mp hh).2
    have hp : 0 < h.natAbs := Int.natAbs_pos.mpr (hS h (mem_filter.mp hh).1)
    have he : h.natAbs = (1 : ℤ).natAbs := by norm_num; omega
    rcases Int.natAbs_eq_natAbs_iff.mp he with he | he <;> simp only [he, mem_insert, mem_singleton, or_true, true_or]
  have hlow : (∑ h ∈ A, ((h : ℝ) ^ 2)⁻¹) ≤ 2 := by
    apply (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ ↦ by positivity)).trans
    norm_num
  have hhigh : (∑ h ∈ B, ((h : ℝ) ^ 2)⁻¹) ≤ 2 := by
    apply (finite_square_reciprocal_tail 1 (by omega) B ?_).trans_eq (by norm_num)
    intro h hh
    exact lt_of_not_ge (mem_filter.mp hh).2
  have he := sum_filter_add_sum_filter_not S (fun h ↦ h.natAbs ≤ 1)
    (fun h ↦ ((h : ℝ) ^ 2)⁻¹)
  change (∑ h ∈ A, ((h : ℝ) ^ 2)⁻¹) + (∑ h ∈ B, ((h : ℝ) ^ 2)⁻¹) = _ at he
  linarith

theorem finite_abs_interval_card {T : ℝ} (hT : 1 ≤ T) (S : Finset ℤ)
    (hS : ∀ h ∈ S, |(h : ℝ)| ≤ T) : (S.card : ℝ) ≤ 3 * T := by
  have hsub : S ⊆ Icc (-(⌊T⌋₊ : ℤ)) (⌊T⌋₊ : ℤ) := by
    intro h hh
    have hn : h.natAbs ≤ ⌊T⌋₊ := Nat.le_floor (by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hS h hh)
    have hncast : (h.natAbs : ℤ) ≤ (⌊T⌋₊ : ℤ) := by exact_mod_cast hn
    have hab : |h| ≤ (⌊T⌋₊ : ℤ) := by simpa only [Int.natCast_natAbs] using hncast
    exact mem_Icc.mpr (abs_le.mp hab)
  have hcard : (S.card : ℝ) ≤ 2 * (⌊T⌋₊ : ℝ) + 1 := by
    have hh := card_le_card hsub
    simp only [Int.card_Icc] at hh
    norm_num at hh
    have hhR : (S.card : ℝ) ≤ (⌊T⌋₊ : ℝ) + 1 + (⌊T⌋₊ : ℝ) := by exact_mod_cast hh
    linarith
  have hf := Nat.floor_le (show 0 ≤ T by linarith)
  linarith

theorem cutoffFourier_quadratic (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    {h : ℤ} (hh : h ≠ 0) :
    ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖ ≤
      (5 * (16 * (r + 1 : ℝ)) ^ 2 / a ^ 2) * ((h : ℝ) ^ 2)⁻¹ := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  apply (DICutoff.schwartzPhi_fourier_decay r 2 (by omega) (mul_ne_zero ha.ne' hh0)).trans_eq
  simp only [abs_mul, abs_of_pos ha, div_pow, mul_pow, sq_abs]
  field_simp
  <;> ring

end

end Erdos287.PairPrimeMoment
