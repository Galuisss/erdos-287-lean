import Erdos287.ClassicalDI.Dispersion.TemplateScale
import Erdos287.RootDistributionReduction.ModerateTypeI.WidthBudget
import Erdos287.RootDistributionReduction.RegularBudgets

namespace Erdos287.ClassicalDI.Dispersion

noncomputable section

open Finset Erdos287.PairPrimeMoment

attribute [local irreducible] sieveDimension M0 Erdos287.sieveDimension Erdos287.M26

theorem two_le_omega_power {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N) :
    (2 : ℝ) ≤ N ^ (1 / (10 : ℝ) ^ 18) := by
  have hv := Threshold.one_le_log_of_quarter_le hN
  have hp := regular_polylog_budget_M26 (Threshold.legacy_quarter_le hN) (J := 1) (by norm_num)
  simp only [pow_one] at hp
  exact (by linarith : (2 : ℝ) ≤ 100 * Real.log N).trans hp

theorem spectral_power_le_smoothing_power {N x : ℝ}
    (hN : 1 ≤ N) (hx : 0 ≤ x) (hxN : x ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18)) :
    x ^ (1 - τ / 4) ≤ N ^ (1 - typeISmoothingExponent / 8) := by
  calc
    _ ≤ (N ^ (1 + 2 / (10 : ℝ) ^ 18)) ^ (1 - τ / 4) :=
      Real.rpow_le_rpow hx hxN (by norm_num [τ])
    _ = N ^ ((1 + 2 / (10 : ℝ) ^ 18) * (1 - τ / 4)) :=
      (Real.rpow_mul (zero_le_one.trans hN) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by norm_num [τ, typeISmoothingExponent])

/-- Spectral and genuine smoothing errors retain a fixed positive saving after every finite family. -/
theorem finite_spectral_smoothing_budget {ι : Type*} (T : Finset ι) (w : ι → ℝ)
    (x : ι → ℝ) (F : ι → ℂ) {N : ℝ} (hN : (M0 : ℝ) ^ (1 / 4 : ℝ) ≤ N)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hx : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ N ^ (1 + 2 / (10 : ℝ) ^ 18))
    (hmass : ∑ i ∈ T, w i ≤ N ^ (13 / (10 : ℝ) ^ 18))
    (hF : ∀ i ∈ T, ‖F i‖ ≤ w i * (x i ^ (1 - τ / 4) + N ^ (1 - typeISmoothingExponent / 8))) :
    ‖∑ i ∈ T, F i‖ ≤ N ^ (1 - typeISmoothingExponent / 16) := by
  have hN0 := Threshold.pos_of_quarter_le hN
  have hN1 := (one_lt_of_M26_quarter_le (Threshold.legacy_quarter_le hN)).le
  have htwo := two_le_omega_power hN
  calc
    _ ≤ ∑ i ∈ T, ‖F i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ T, w i * (2 * N ^ (1 - typeISmoothingExponent / 8)) := by
      apply sum_le_sum
      intro i hi
      apply (hF i hi).trans
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have hp := spectral_power_le_smoothing_power hN1 (hx i hi).1 (hx i hi).2
      linarith only [hp]
    _ = (∑ i ∈ T, w i) * (2 * N ^ (1 - typeISmoothingExponent / 8)) := (sum_mul ..).symm
    _ ≤ N ^ (13 / (10 : ℝ) ^ 18) * (N ^ (1 / (10 : ℝ) ^ 18) * N ^ (1 - typeISmoothingExponent / 8)) :=
      mul_le_mul hmass (mul_le_mul_of_nonneg_right htwo (by positivity))
        (by positivity) (by positivity)
    _ = N ^ (1 - typeISmoothingExponent / 8 + 14 / (10 : ℝ) ^ 18) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [typeISmoothingExponent])

end
end Erdos287.ClassicalDI.Dispersion
