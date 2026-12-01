module

public import Erdos287.KuznetsovRadial.WatsonCutoff

/-! Every polynomial moment of the actual compact cutoff's Fourier density is finite. -/

@[expose] public section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

def watsonCutoffFourierBudget (n : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (2 * Real.pi) ^ n) *
    ((∫ d : ℝ, ‖watsonCutoff d‖) + ((2 * Real.pi) ^ n)⁻¹ *
      ∫ d : ℝ, ‖iteratedDeriv n watsonCutoff d‖)

lemma watsonCutoffFourierBudget_nonnegative (n : ℕ) : 0 ≤ watsonCutoffFourierBudget n := by
  have h0 : 0 ≤ ∫ d : ℝ, ‖watsonCutoff d‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hn : 0 ≤ ∫ d : ℝ, ‖iteratedDeriv n watsonCutoff d‖ := integral_nonneg (fun _ => norm_nonneg _)
  unfold watsonCutoffFourierBudget
  positivity

theorem watsonCutoffDensity_weighted_bound (n : ℕ) (s : ℝ) :
    (1 + |s| ^ n) * ‖watsonCutoffDensity s‖ ≤ watsonCutoffFourierBudget n := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hfreq := Real.one_add_pow_mul_norm_fourier_le
    (watsonCutoff_contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun j _ => watsonCutoff_iteratedDeriv_integrable j) (s / c)
  have habs : |s| ^ n = c ^ n * |s / c| ^ n := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hpoly : 1 + |s| ^ n ≤ (1 + c ^ n) * (1 + |s / c| ^ n) := by
    rw [habs]
    nlinarith [pow_nonneg hc.le n, pow_nonneg (abs_nonneg (s / c)) n]
  change (1 + |s| ^ n) * ‖(1 / c : ℝ) • 𝓕 watsonCutoff (s / c)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  calc
    _ ≤ ((1 + c ^ n) * (1 + |s / c| ^ n)) * ((1 / c) * ‖𝓕 watsonCutoff (s / c)‖) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((1 / c) * (1 + c ^ n)) * ((1 + |s / c| ^ n) * ‖𝓕 watsonCutoff (s / c)‖) := by ring
    _ ≤ ((1 / c) * (1 + c ^ n)) *
        ((∫ d : ℝ, ‖watsonCutoff d‖) + (c ^ n)⁻¹ * ∫ d : ℝ, ‖iteratedDeriv n watsonCutoff d‖) :=
      mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ = _ := rfl

/-- An actual fixed integrable Fourier majorant pays every polynomial loss in the cutoff
removal, including the full twelve powers from six Bessel integrations by parts. -/
theorem watsonCutoffDensity_polynomial_integrable (r : ℕ) :
    Integrable (fun s : ℝ => (1 + |s|) ^ r * ‖watsonCutoffDensity s‖) := by
  have hc : Continuous watsonCutoffDensity := continuous_angularFourierDensity watsonCutoff_integrable
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ (r + 1) * watsonCutoffFourierBudget (r + 2))).mono'
    (by fun_prop)
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ (r + 2) ≤ (2 : ℝ) ^ (r + 1) * (1 + |s| ^ (r + 2)) := by
    have h := add_pow_le zero_le_one (abs_nonneg s) (r + 2)
    simpa only [one_pow, show r + 2 - 1 = r + 1 by omega] using h
  calc
    _ ≤ (1 + |s|) ^ (r + 2) * ‖watsonCutoffDensity s‖ := by
      rw [pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) r) (norm_nonneg (watsonCutoffDensity s)))]
    _ ≤ ((2 : ℝ) ^ (r + 1) * (1 + |s| ^ (r + 2))) * ‖watsonCutoffDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (watsonCutoffDensity_weighted_bound (r + 2) s) (by positivity)

end

end Erdos287.KuznetsovRadial
