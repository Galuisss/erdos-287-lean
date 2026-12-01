import Erdos287.RootDistributionReduction.CutoffLatticeElementary
import Erdos287.RootDistributionReduction.CutoffLogDerivatives

namespace Erdos287.PairPrimeMoment

noncomputable section

open Finset
open scoped SchwartzMap FourierTransform

/-- The original cutoff has an explicit nonzero-frequency lattice L1 bound,
uniform in every positive mesh. -/
theorem cutoffFourier_finite_lattice_l1 (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : 0 < a)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) ≤
      100 * (16 * (r + 1 : ℝ)) / a := by
  classical
  let K : ℝ := 16 * (r + 1 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hquad (T : Finset ℤ) (hT : T ⊆ S) :
      (∑ h ∈ T, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) ≤
        (5 * K ^ 2 / a ^ 2) * ∑ h ∈ T, ((h : ℝ) ^ 2)⁻¹ := by
    rw [mul_sum]
    exact sum_le_sum fun h hh ↦ cutoffFourier_quadratic r hr ha (hS h (hT hh))
  by_cases hKa : K ≤ a
  · apply (hquad S (Subset.refl _)).trans
    apply (mul_le_mul_of_nonneg_left (finite_square_reciprocal_nonzero S hS)
      (by positivity : 0 ≤ 5 * K ^ 2 / a ^ 2)).trans
    change (5 * K ^ 2 / a ^ 2) * 4 ≤ 100 * K / a
    rw [show (5 * K ^ 2 / a ^ 2) * 4 = 20 * K ^ 2 / a ^ 2 by ring]
    apply (div_le_div_iff₀ (sq_pos_of_pos ha) ha).mpr
    have hh := mul_le_mul_of_nonneg_left hKa (show 0 ≤ K * a by positivity)
    nlinarith [mul_nonneg hK.le (sq_nonneg a)]
  · let T := 2 * K / a
    have hT : 2 ≤ T := (le_div_iff₀ ha).mpr (by linarith [lt_of_not_ge hKa])
    let A : Finset ℤ := S.filter (fun h : ℤ ↦ |(h : ℝ)| ≤ T)
    let B : Finset ℤ := S.filter (fun h : ℤ ↦ ¬|(h : ℝ)| ≤ T)
    have hlow : (∑ h ∈ A, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) ≤ 15 * T := by
      calc
        _ ≤ ∑ _h ∈ A, (5 : ℝ) := by
          apply sum_le_sum
          intro h hh
          simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
            cutoffFourier_iteratedDeriv_bound r 0 (a * h)
        _ = (A.card : ℝ) * 5 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * T) * 5 := mul_le_mul_of_nonneg_right
          (finite_abs_interval_card (by linarith) A (fun h hh ↦ (mem_filter.mp hh).2)) (by norm_num)
        _ = _ := by ring
    have hhigh : (∑ h ∈ B, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) ≤
        (5 * K ^ 2 / a ^ 2) * (4 / T) := by
      apply (hquad B (filter_subset _ _)).trans
      exact mul_le_mul_of_nonneg_left (finite_real_square_reciprocal_tail hT B
        (fun h hh ↦ lt_of_not_ge (mem_filter.mp hh).2)) (by positivity)
    have he := sum_filter_add_sum_filter_not S (fun h : ℤ ↦ |(h : ℝ)| ≤ T)
      (fun h ↦ ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖)
    change (∑ h ∈ A, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) +
      (∑ h ∈ B, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) = _ at he
    have hc : 15 * T + (5 * K ^ 2 / a ^ 2) * (4 / T) = 40 * K / a := by
      dsimp [T]
      field_simp
      <;> ring
    change (∑ h ∈ S, ‖𝓕 (DICutoff.schwartzPhi r) (a * h)‖) ≤ 100 * K / a
    rw [← he]
    apply (add_le_add hlow hhigh).trans
    rw [hc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hK]) ha.le

attribute [local irreducible] sieveDimension M26 DICutoff.order

theorem cutoffFourier_finite_lattice_l1_M26 {N a : ℝ}
    (hN : (M26 : ℝ) ^ (1 / 4 : ℝ) ≤ N) (ha : 0 < a)
    (S : Finset ℤ) (hS : ∀ h ∈ S, h ≠ 0) :
    (∑ h ∈ S, ‖𝓕 (DICutoff.schwartzPhi DICutoff.order) (a * h)‖) ≤
      N ^ DITail.omega / a := by
  apply (cutoffFourier_finite_lattice_l1 DICutoff.order (by
    unfold DICutoff.order
    norm_num) ha S hS).trans
  apply div_le_div_of_nonneg_right _ ha.le
  apply (show 100 * (16 * (DICutoff.order + 1 : ℝ)) ≤ (10 : ℝ) ^ 200 by
    norm_num [DICutoff.order]).trans
  exact fixed_large_log_derivative_constant_M26 hN

end

end Erdos287.PairPrimeMoment
