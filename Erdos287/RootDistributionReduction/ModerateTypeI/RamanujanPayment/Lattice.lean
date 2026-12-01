import Erdos287.RootDistributionReduction.CutoffLatticeElementary
import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset MeasureTheory
open scoped SchwartzMap FourierTransform

theorem finite_lattice_l1_of_quadratic {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (f : ℤ → ℝ) (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0)
    (hzero : ∀ h ∈ S, f h ≤ C)
    (hquad : ∀ h ∈ S, f h ≤ (C / a ^ 2) * ((h : ℝ) ^ 2)⁻¹) :
    (∑ h ∈ S, f h) ≤ 20 * C / a := by
  classical
  have hquadratic (T : Finset ℤ) (hT : T ⊆ S) :
      (∑ h ∈ T, f h) ≤ (C / a ^ 2) * ∑ h ∈ T, ((h : ℝ) ^ 2)⁻¹ := by
    rw [mul_sum]
    exact sum_le_sum fun h hh ↦ hquad h (hT hh)
  by_cases ha1 : 1 ≤ a
  · apply (hquadratic S (Subset.refl _)).trans
    apply (mul_le_mul_of_nonneg_left (finite_square_reciprocal_nonzero S hS)
      (by positivity : 0 ≤ C / a ^ 2)).trans
    rw [show C / a ^ 2 * 4 = (4 * C) / a ^ 2 by ring]
    apply (div_le_div_iff₀ (sq_pos_of_pos ha) ha).mpr
    have hh := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ C * a by positivity)
    nlinarith
  · let T := 2 / a
    have hT : 2 ≤ T := (le_div_iff₀ ha).mpr (by linarith [lt_of_not_ge ha1])
    let A := S.filter (fun h : ℤ ↦ |(h : ℝ)| ≤ T)
    let B := S.filter (fun h : ℤ ↦ ¬|(h : ℝ)| ≤ T)
    have hlow : (∑ h ∈ A, f h) ≤ 3 * T * C := by
      calc
        _ ≤ ∑ _h ∈ A, C := sum_le_sum fun h hh ↦ hzero h (mem_filter.mp hh).1
        _ = (A.card : ℝ) * C := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (finite_abs_interval_card (by linarith) A (fun h hh ↦ (mem_filter.mp hh).2)) hC
    have hhigh : (∑ h ∈ B, f h) ≤ (C / a ^ 2) * (4 / T) := by
      apply (hquadratic B (filter_subset _ _)).trans
      exact mul_le_mul_of_nonneg_left (finite_real_square_reciprocal_tail hT B
        (fun h hh ↦ lt_of_not_ge (mem_filter.mp hh).2)) (by positivity)
    have he := sum_filter_add_sum_filter_not S (fun h : ℤ ↦ |(h : ℝ)| ≤ T) f
    change (∑ h ∈ A, f h) + (∑ h ∈ B, f h) = _ at he
    rw [← he]
    apply (add_le_add hlow hhigh).trans
    have hc : 3 * T * C + (C / a ^ 2) * (4 / T) = 8 * C / a := by
      dsimp [T]
      field_simp
      <;> ring
    rw [hc]
    exact div_le_div_of_nonneg_right (by linarith) ha.le

theorem schwartz_fourier_finite_lattice_l1 (ψ : 𝓢(ℝ, ℂ)) {M B a : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (ha : 0 < a)
    (hzero : (∫ x : ℝ, ‖ψ x‖) ≤ M * B)
    (htwo : M ^ 2 * (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖𝓕 ψ (a * h)‖) ≤ 20 * B / a := by
  have hb := finite_lattice_l1_of_quadratic (mul_pos hM ha) (mul_nonneg hM.le hB)
    (fun h ↦ ‖𝓕 ψ (a * h)‖) S hS
    (fun h hh ↦ (Real.norm_fourier_le_integral_norm _ _).trans hzero) ?_
  · convert hb using 1
    field_simp
  · intro h hh
    have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hS h hh
    have hf := schwartz_fourier_decay ψ 2 (mul_ne_zero ha.ne' hh0)
    have hi : (∫ x : ℝ, ‖iteratedDeriv 2 (ψ : ℝ → ℂ) x‖) ≤ M * B / M ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hM)).mpr (by simpa only [mul_comm] using htwo)
    apply (hf.trans (div_le_div_of_nonneg_right hi (by positivity))).trans_eq
    rw [abs_mul, abs_of_pos ha, mul_pow, sq_abs]
    field_simp

end

end Erdos287.PairPrimeMoment
