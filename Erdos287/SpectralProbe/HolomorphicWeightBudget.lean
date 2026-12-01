import Erdos287.KuznetsovRadial.SameSignNeumannPetersson

/-! An explicit total budget for the genuine all-weight Neumann spectral multiplier. -/

namespace Erdos287.SpectralProbe

noncomputable section

open KuznetsovRadial BesselTransform

set_option backward.isDefEq.respectTransparency false

lemma neumannPeterssonWeight_geometric {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    ‖neumannPeterssonWeight g k‖ ≤
      (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ k := by
  have hc : 0 ≤ 2 * derivativeBudget g / Real.pi := by
    exact div_nonneg (mul_nonneg (by norm_num) (derivativeBudget_nonneg g)) Real.pi_pos.le
  have hf : (1 : ℝ) ≤ (2 * k + 1).factorial := by
    exact_mod_cast Nat.factorial_pos (2 * k + 1)
  have hp : (2 / 100 : ℝ) ^ (2 * k + 1) ≤ (2 / 100 : ℝ) ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  exact (norm_neumannPeterssonWeight_le g k).trans
    ((div_le_self (by positivity) hf).trans (mul_le_mul_of_nonneg_left hp hc))

/-- All even holomorphic weights, including weight two, cost one derivative budget in total. -/
lemma tsum_norm_neumannPeterssonWeight_le {Y : ℝ} (g : LogTest Y) :
    (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) ≤ derivativeBudget g := by
  have hs : Summable (fun k : ℕ =>
      (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 100)
      (by norm_num : (2 / 100 : ℝ) < 1)).mul_left _
  apply ((summable_norm_neumannPeterssonWeight g).tsum_le_tsum
    (neumannPeterssonWeight_geometric g) hs).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2 / 100) (by norm_num : (2 / 100 : ℝ) < 1)]
  norm_num only [show (1 - (2 / 100 : ℝ))⁻¹ = 50 / 49 by norm_num]
  have hD := derivativeBudget_nonneg g
  have hπ := Real.pi_gt_three
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  calc
    Real.pi * (2 * derivativeBudget g / Real.pi * (50 / 49)) =
        (100 / 49 : ℝ) * derivativeBudget g := by field_simp; ring
    _ ≤ Real.pi * derivativeBudget g := by nlinarith

end
end Erdos287.SpectralProbe
