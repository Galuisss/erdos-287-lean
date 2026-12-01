import Erdos287.ClassicalDI.Dispersion.TypeILowHeight
import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail
import Erdos287.RootDistributionReduction.CutoffLatticeElementary

namespace Erdos287.ClassicalDI.FirstPoisson

noncomputable section
open Finset MeasureTheory
open Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform

attribute [local irreducible] DICutoff.order

def cutoffScale : ℝ := 16 * (DICutoff.order + 1 : ℝ)

theorem cutoffScale_pos : 0 < cutoffScale := by unfold cutoffScale; positivity

def nonzeroFrequency (M : ℝ) (q c : ℕ) [NeZero q]
    (V : Finset ℕ) (β : ℕ → ℂ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else unitSingleRootFrequency M q c V β h

theorem firstFourier_square_majorant {M q : ℝ} (hM : 0 < M) (hq : 0 < q)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j)
    (h : ℤ) (hh : h ≠ 0) :
    ‖𝓕 (DICutoff.schwartzPhi DICutoff.order) ((M / q) * h)‖ ≤
      5 * (cutoffScale * (q / M)) ^ j * ((h : ℝ) ^ 2)⁻¹ := by
  have hr : 0 < M / q := div_pos hM hq
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hab : 1 ≤ |(h : ℝ)| := by
    have hz : (1 : ℤ) ≤ |h| := by have := abs_pos.mpr hh; omega
    exact_mod_cast hz
  have hi : 0 ≤ |(h : ℝ)|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
  have hi1 : |(h : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hab
  calc
    _ ≤ 5 * (16 * (DICutoff.order + 1 : ℝ) / |(M / q) * (h : ℝ)|) ^ j :=
      DICutoff.schwartzPhi_fourier_decay _ j hj (mul_ne_zero hr.ne' hhR)
    _ = 5 * (cutoffScale * (q / M)) ^ j * (|(h : ℝ)|⁻¹) ^ j := by
      rw [abs_mul, abs_of_pos hr]
      dsimp only [cutoffScale]
      rw [mul_assoc, ← mul_pow]
      congr 2
      field_simp
    _ ≤ 5 * (cutoffScale * (q / M)) ^ j * (|(h : ℝ)|⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi hi1 hj2) (by positivity [cutoffScale_pos])
    _ = _ := by rw [inv_pow, sq_abs]

theorem nonzeroFrequency_square_majorant {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j) (h : ℤ) :
    ‖nonzeroFrequency M q c V β h‖ ≤
      (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) *
        ((h : ℝ) ^ 2)⁻¹ := by
  by_cases hh : h = 0
  · simp [nonzeroFrequency, hh]
  · rw [nonzeroFrequency, if_neg hh]
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    simp only [unitSingleRootFrequency, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hM, Complex.norm_natCast, abs_of_pos hq]
    calc
      _ ≤ (M / q * (5 * (cutoffScale * ((q : ℝ) / M)) ^ j * ((h : ℝ) ^ 2)⁻¹)) *
          (2 * (q : ℝ) * ∑ v ∈ V, ‖β v‖) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (firstFourier_square_majorant hM hq j hj hj2 h hh)
            (by positivity))
          (Dispersion.unitSingleCompletedRoot_norm_bound q c V β h)
          (norm_nonneg _) (by positivity [cutoffScale_pos])
      _ = _ := by field_simp; ring

theorem nonzeroFrequency_summable_norm {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ) :
    Summable (fun h : ℤ ↦ ‖nonzeroFrequency M q c V β h‖) := by
  have hs : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (nonzeroFrequency_square_majorant hM q c V β 2 (by norm_num [DICutoff.order]) (by omega))
    (hs.mul_left _)

theorem square_reciprocal_sum_le_four : (∑' h : ℤ, ((h : ℝ) ^ 2)⁻¹) ≤ 4 := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
  intro S
  have he : (∑ h ∈ S, ((h : ℝ) ^ 2)⁻¹) =
      ∑ h ∈ S.erase 0, ((h : ℝ) ^ 2)⁻¹ :=
    by
      by_cases hz : 0 ∈ S
      · have he := sum_erase_add S (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) hz
        norm_num at he
        exact he.symm
      · rw [erase_eq_of_notMem hz]
  rw [he]
  exact finite_square_reciprocal_nonzero _ (fun _ hh ↦ (mem_erase.mp hh).1)

theorem nonzeroFrequency_tsum_norm {M : ℝ} (hM : 0 < M)
    (q c : ℕ) [NeZero q] (V : Finset ℕ) (β : ℕ → ℂ)
    (j : ℕ) (hj : j ≤ DICutoff.order + 1) (hj2 : 2 ≤ j) :
    (∑' h : ℤ, ‖nonzeroFrequency M q c V β h‖) ≤
      40 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖ := by
  have hs : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))
  calc
    _ ≤ ∑' h : ℤ,
        (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) *
          ((h : ℝ) ^ 2)⁻¹ :=
      (nonzeroFrequency_summable_norm hM q c V β).tsum_le_tsum
        (nonzeroFrequency_square_majorant hM q c V β j hj hj2) (hs.mul_left _)
    _ = (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) *
        ∑' h : ℤ, ((h : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ (10 * M * (cutoffScale * ((q : ℝ) / M)) ^ j * ∑ v ∈ V, ‖β v‖) * 4 :=
      mul_le_mul_of_nonneg_left square_reciprocal_sum_le_four (by positivity [cutoffScale_pos])
    _ = _ := by ring

end
end Erdos287.ClassicalDI.FirstPoisson
