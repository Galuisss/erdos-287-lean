import Erdos287.ClassicalDI.Tests.DerivativeBudget
import Erdos287.KuznetsovRadial.AngularFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The Fourier density of the actual level window and its eighth-moment budget for the modulus weight. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial BesselTransform
open scoped Topology ContDiff FourierTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def densityComplex (x : ℝ) : ℂ := density x

theorem densityComplex_contDiff : ContDiff ℝ ∞ densityComplex :=
  Complex.ofRealCLM.contDiff.comp density_contDiff

theorem densityComplex_hasCompactSupport : HasCompactSupport densityComplex := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(17/100 : ℝ)) (17/100)) isCompact_Icc
  intro x hx
  exact density_support (fun hz => hx (by simp only [densityComplex, hz, Complex.ofReal_zero]))

theorem densityComplex_deriv_l1_bound (j : ℕ) (hj : j ≤ 12) :
    (∫ x : ℝ, ‖iteratedDeriv j densityComplex x‖) ≤ (100 : ℝ) ^ j := by
  have he := iteratedDeriv_ofReal_smooth density_contDiff j
  change iteratedDeriv j densityComplex = _ at he
  rw [he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using integral_abs_density_deriv j hj

lemma densityComplex_iteratedDeriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j densityComplex) := by
  induction j with
  | zero => exact densityComplex_hasCompactSupport
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma densityComplex_iteratedDeriv_integrable (j : ℕ) : Integrable (iteratedDeriv j densityComplex) :=
  (ContDiff.continuous_iteratedDeriv j densityComplex_contDiff (by simp)).integrable_of_hasCompactSupport
    (densityComplex_iteratedDeriv_compact j)

lemma densityComplex_integrable : Integrable densityComplex := densityComplex_iteratedDeriv_integrable 0

lemma densityComplex_fourier_integrable : Integrable (𝓕 densityComplex) := by
  let W := densityComplex_hasCompactSupport.toSchwartzMap densityComplex_contDiff
  simpa only [SchwartzMap.fourier_coe] using (𝓕 W).integrable

def densityFourierDensity (s : ℝ) : ℂ := angularFourierDensity densityComplex s

theorem densityFourierDensity_integrable : Integrable densityFourierDensity :=
  angularFourierDensity_integrable densityComplex_fourier_integrable

theorem densityFourierDensity_continuous : Continuous densityFourierDensity :=
  continuous_angularFourierDensity densityComplex_integrable

def densityFourierBudget (n : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (2 * Real.pi) ^ n) *
    ((∫ d : ℝ, ‖densityComplex d‖) + ((2 * Real.pi) ^ n)⁻¹ *
      ∫ d : ℝ, ‖iteratedDeriv n densityComplex d‖)

theorem densityFourierDensity_weighted_bound (n : ℕ) (s : ℝ) :
    (1 + |s| ^ n) * ‖densityFourierDensity s‖ ≤ densityFourierBudget n := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hfreq := Real.one_add_pow_mul_norm_fourier_le
    (densityComplex_contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun j _ => densityComplex_iteratedDeriv_integrable j) (s / c)
  have habs : |s| ^ n = c ^ n * |s / c| ^ n := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hpoly : 1 + |s| ^ n ≤ (1 + c ^ n) * (1 + |s / c| ^ n) := by
    rw [habs]
    nlinarith [pow_nonneg hc.le n, pow_nonneg (abs_nonneg (s / c)) n]
  change (1 + |s| ^ n) * ‖(1 / c : ℝ) • 𝓕 densityComplex (s / c)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  calc
    _ ≤ ((1 + c ^ n) * (1 + |s / c| ^ n)) * ((1 / c) * ‖𝓕 densityComplex (s / c)‖) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((1 / c) * (1 + c ^ n)) * ((1 + |s / c| ^ n) * ‖𝓕 densityComplex (s / c)‖) := by ring
    _ ≤ ((1 / c) * (1 + c ^ n)) *
        ((∫ d : ℝ, ‖densityComplex d‖) + (c ^ n)⁻¹ * ∫ d : ℝ, ‖iteratedDeriv n densityComplex d‖) :=
      mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ = _ := rfl

theorem densityFourierBudget_four_le : densityFourierBudget 4 ≤ (10 : ℝ) ^ (12 : ℕ) := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 4 ≤ (8 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 4)⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (pow_pos hc0 4)).mpr (one_le_pow₀ hc)
  have h0 := densityComplex_deriv_l1_bound 0 (by norm_num : 0 ≤ 12)
  have h8 := densityComplex_deriv_l1_bound 4 (by norm_num : 4 ≤ 12)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold densityFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 4) * (1 + 1 * (100 : ℝ) ^ 4) := by gcongr
    _ ≤ _ := by norm_num

theorem densityFourierDensity_second_integrable :
    Integrable (fun s : ℝ => (1 + |s|) ^ 2 * ‖densityFourierDensity s‖) := by
  have hm : Continuous (fun s : ℝ => (1 + |s|) ^ 2 * ‖densityFourierDensity s‖) :=
    ((continuous_const.add continuous_abs).pow 2).mul densityFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ 3 * densityFourierBudget 4)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ 4 ≤ (2 : ℝ) ^ 3 * (1 + |s| ^ 4) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 4
  calc
    _ ≤ (1 + |s|) ^ 4 * ‖densityFourierDensity s‖ := by
      rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 2) (norm_nonneg (densityFourierDensity s)))]
    _ ≤ ((2 : ℝ) ^ 3 * (1 + |s| ^ 4)) * ‖densityFourierDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (densityFourierDensity_weighted_bound 4 s) (by positivity)

theorem densityFourierDensity_second_moment_le :
    (∫ s : ℝ, (1 + |s|) ^ 2 * ‖densityFourierDensity s‖) ≤ (10 : ℝ) ^ (15 : ℕ) := by
  have hpoint (s : ℝ) : (1 + |s|) ^ 2 * ‖densityFourierDensity s‖ ≤
      ((2 : ℝ) ^ 3 * (10 : ℝ) ^ (12 : ℕ)) * (1 + s ^ 2)⁻¹ := by
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
    have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    have hpow : (1 + |s|) ^ 4 ≤ (2 : ℝ) ^ 3 * (1 + |s| ^ 4) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg s) 4
    have hh := (densityFourierDensity_weighted_bound 4 s).trans densityFourierBudget_four_le
    calc
      _ ≤ (1 + |s|) ^ 4 * ‖densityFourierDensity s‖ := by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
        nlinarith [mul_le_mul_of_nonneg_right hsq
          (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) 2) (norm_nonneg (densityFourierDensity s)))]
      _ ≤ ((2 : ℝ) ^ 3 * (1 + |s| ^ 4)) * ‖densityFourierDensity s‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity)
  calc
    _ ≤ ∫ s : ℝ, ((2 : ℝ) ^ 3 * (10 : ℝ) ^ (12 : ℕ)) * (1 + s ^ 2)⁻¹ :=
      integral_mono densityFourierDensity_second_integrable (integrable_inv_one_add_sq.const_mul _) hpoint
    _ = ((2 : ℝ) ^ 3 * (10 : ℝ) ^ (12 : ℕ)) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]

end
end Erdos287.ClassicalDI.Tests
