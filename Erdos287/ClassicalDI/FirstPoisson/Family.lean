import Erdos287.ClassicalDI.FirstPoisson.Frequency

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

theorem firstRootFamily_tsum_bound {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M : ℝ} (hM : 0 < M) (q : ℕ) [NeZero q] (c : ι → ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j) :
    ‖∑ a ∈ S, C a * ∑' h : ℤ, nonzeroFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) *
        (40 * cutoffScale ^ j * ((q : ℝ) / M) ^ j) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ S, ‖C a‖ *
        (40 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_tsum_le_tsum_norm (nonzeroFrequency_summable_norm hM q (c a) V β)).trans
          (nonzeroFrequency_tsum_norm hM q (c a) V β j hj hj2)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, mul_pow]; ring

theorem nonzeroFrequency_tail_norm {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j)
    (H : ℕ) (hH : 0 < H) :
    (∑' h : {h : ℤ // H < h.natAbs}, ‖nonzeroFrequency M q c V β h.val‖) ≤
      20 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * (∑ v ∈ V, ‖β v‖) / H := by
  have hs : Summable (fun h : {h : ℤ // H < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hs : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
    exact hs.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // H < h.natAbs},
        (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) *
          ((h.val : ℝ) ^ 2)⁻¹ :=
      ((nonzeroFrequency_summable_norm hM q c V β).subtype _).tsum_le_tsum
        (fun h ↦ nonzeroFrequency_square_majorant hM q c V β j hj hj2 h.val)
        (hs.mul_left _)
    _ = (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) *
        ∑' h : {h : ℤ // H < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) * (2 / H) :=
      mul_le_mul_of_nonneg_left (DITail.square_reciprocal_tail H hH) (by positivity [cutoffScale_pos])
    _ = _ := by ring

theorem nonzeroFrequency_truncation {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j)
    (H : ℕ) (hH : 0 < H) :
    ‖(∑' h : ℤ, nonzeroFrequency M q c V β h) -
      ∑ h ∈ DIPoisson.finiteFrequencies H, nonzeroFrequency M q c V β h‖ ≤
      20 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * (∑ v ∈ V, ‖β v‖) / H := by
  classical
  let e : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H} ≃ {h : ℤ // H < h.natAbs} :=
    Equiv.subtypeEquivRight (fun h ↦ by rw [DIPoisson.mem_finiteFrequencies, not_le])
  have he := e.tsum_eq (fun h ↦ nonzeroFrequency M q c V β h.val)
  change (∑' h : {h : ℤ // h ∉ DIPoisson.finiteFrequencies H}, nonzeroFrequency M q c V β h.val) =
    ∑' h : {h : ℤ // H < h.natAbs}, nonzeroFrequency M q c V β h.val at he
  have hs := ((nonzeroFrequency_summable_norm hM q c V β).of_norm.sum_add_tsum_subtype_compl
    (DIPoisson.finiteFrequencies H)).symm
  rw [he] at hs
  rw [hs, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm ((nonzeroFrequency_summable_norm hM q c V β).subtype _)).trans
    (nonzeroFrequency_tail_norm hM q c V β j hj hj2 H hH)

theorem firstRootFamily_truncation {ι : Type*} (S : Finset ι) (C : ι → ℂ)
    {M : ℝ} (hM : 0 < M) (q : ℕ) [NeZero q] (c : ι → ℕ)
    (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j)
    (H : ℕ) (hH : 0 < H) :
    ‖(∑ a ∈ S, C a * ∑' h : ℤ, nonzeroFrequency M q (c a) V β h) -
      ∑ a ∈ S, C a * ∑ h ∈ DIPoisson.finiteFrequencies H, nonzeroFrequency M q (c a) V β h‖ ≤
      M * (∑ a ∈ S, ‖C a‖) * (∑ v ∈ V, ‖β v‖) *
        (20 * cutoffScale ^ j * ((q : ℝ) / M) ^ j / H) := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ S, ‖C a‖ *
        (20 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * (∑ v ∈ V, ‖β v‖) / H) := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (nonzeroFrequency_truncation hM q (c a) V β j hj hj2 H hH) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, mul_pow]; ring

end
end Erdos287.ClassicalDI.FirstPoisson
