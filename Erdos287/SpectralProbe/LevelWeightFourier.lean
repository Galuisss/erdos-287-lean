import Erdos287.SpectralProbe.LevelWeight
import Erdos287.KuznetsovRadial.AngularFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A genuine Fourier density and its numerical sixth-moment budget for the modulus weight. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial
open scoped Topology ContDiff FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

lemma levelLogWeight_iteratedDeriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j levelLogWeight) := by
  induction j with
  | zero => exact levelLogWeight_hasCompactSupport
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma levelLogWeight_iteratedDeriv_integrable (j : ℕ) : Integrable (iteratedDeriv j levelLogWeight) :=
  (ContDiff.continuous_iteratedDeriv j levelLogWeight_contDiff (by simp)).integrable_of_hasCompactSupport
    (levelLogWeight_iteratedDeriv_compact j)

lemma levelLogWeight_integrable : Integrable levelLogWeight := levelLogWeight_iteratedDeriv_integrable 0

lemma levelLogWeight_fourier_integrable : Integrable (𝓕 levelLogWeight) := by
  let W := levelLogWeight_hasCompactSupport.toSchwartzMap levelLogWeight_contDiff
  simpa only [SchwartzMap.fourier_coe] using (𝓕 W).integrable

def levelFourierDensity (s : ℝ) : ℂ := angularFourierDensity levelLogWeight s

theorem levelFourierDensity_integrable : Integrable levelFourierDensity :=
  angularFourierDensity_integrable levelLogWeight_fourier_integrable

theorem levelFourierDensity_continuous : Continuous levelFourierDensity :=
  continuous_angularFourierDensity levelLogWeight_integrable

def levelFourierBudget (n : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (2 * Real.pi) ^ n) *
    ((∫ d : ℝ, ‖levelLogWeight d‖) + ((2 * Real.pi) ^ n)⁻¹ *
      ∫ d : ℝ, ‖iteratedDeriv n levelLogWeight d‖)

theorem levelFourierDensity_weighted_bound (n : ℕ) (s : ℝ) :
    (1 + |s| ^ n) * ‖levelFourierDensity s‖ ≤ levelFourierBudget n := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hfreq := Real.one_add_pow_mul_norm_fourier_le
    (levelLogWeight_contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun j _ => levelLogWeight_iteratedDeriv_integrable j) (s / c)
  have habs : |s| ^ n = c ^ n * |s / c| ^ n := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hpoly : 1 + |s| ^ n ≤ (1 + c ^ n) * (1 + |s / c| ^ n) := by
    rw [habs]
    nlinarith [pow_nonneg hc.le n, pow_nonneg (abs_nonneg (s / c)) n]
  change (1 + |s| ^ n) * ‖(1 / c : ℝ) • 𝓕 levelLogWeight (s / c)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  calc
    _ ≤ ((1 + c ^ n) * (1 + |s / c| ^ n)) * ((1 / c) * ‖𝓕 levelLogWeight (s / c)‖) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((1 / c) * (1 + c ^ n)) * ((1 + |s / c| ^ n) * ‖𝓕 levelLogWeight (s / c)‖) := by ring
    _ ≤ ((1 / c) * (1 + c ^ n)) *
        ((∫ d : ℝ, ‖levelLogWeight d‖) + (c ^ n)⁻¹ * ∫ d : ℝ, ‖iteratedDeriv n levelLogWeight d‖) :=
      mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ = _ := rfl

theorem levelFourierBudget_eight_le : levelFourierBudget 8 ≤ 1000000000000000000000000 := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 8 ≤ (8 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 8)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (pow_pos hc0 8)).mpr (one_le_pow₀ hc)
  have h0 := levelLogWeight_iteratedDeriv_integral (by norm_num : 0 ≤ 17)
  have h8 := levelLogWeight_iteratedDeriv_integral (by norm_num : 8 ≤ 17)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold levelFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 8) * (6 + 1 * (6 * (68 : ℝ) ^ 8)) := by gcongr
    _ ≤ _ := by norm_num

theorem levelFourierDensity_sixth_integrable :
    Integrable (fun s : ℝ => (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) := by
  have hm : Continuous (fun s : ℝ => (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) :=
    ((continuous_const.add continuous_abs).pow 6).mul levelFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 7 * levelFourierBudget 8)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
  calc
    _ ≤ (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ := by
      rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 6) (norm_nonneg (levelFourierDensity s)))]
    _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖levelFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (levelFourierDensity_weighted_bound 8 s) (by positivity)

theorem levelFourierDensity_sixth_moment_le :
    (∫ s : ℝ, (1 + |s|) ^ 6 * ‖levelFourierDensity s‖) ≤ 1000000000000000000000000000000 := by
  have hpoint (s : ℝ) : (1 + |s|) ^ 6 * ‖levelFourierDensity s‖ ≤
      ((2 : ℝ) ^ 7 * 1000000000000000000000000) * (1 + s ^ 2)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
    have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hpow : (1 + |s|) ^ 8 ≤ (2 : ℝ) ^ 7 * (1 + |s| ^ 8) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 8
    have hh := (levelFourierDensity_weighted_bound 8 s).trans levelFourierBudget_eight_le
    calc
      _ ≤ (1 + |s|) ^ 8 * ‖levelFourierDensity s‖ := by
        rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 6) (norm_nonneg (levelFourierDensity s)))]
      _ ≤ ((2 : ℝ) ^ 7 * (1 + |s| ^ 8)) * ‖levelFourierDensity s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ∫ s : ℝ, ((2 : ℝ) ^ 7 * 1000000000000000000000000) * (1 + s ^ 2)⁻¹ :=
      integral_mono levelFourierDensity_sixth_integrable (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = ((2 : ℝ) ^ 7 * 1000000000000000000000000) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]

end
end Erdos287.SpectralProbe
