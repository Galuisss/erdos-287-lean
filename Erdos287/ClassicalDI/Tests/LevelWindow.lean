import Erdos287.ClassicalDI.Tests.DerivativeBudget

/-! The same density convolved with the logarithmic level interval. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set KernelIntegrals BesselTransform
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

def levelWeightReal (u : ℝ) : ℝ := 2 * uniformAverage 2 density (u + 1 / 2)
def levelWeight (u : ℝ) : ℂ := levelWeightReal u

theorem levelWeightReal_eq_integral (u : ℝ) :
    levelWeightReal u = ∫ t in u - 3 / 2..u + 1 / 2, density t := by
  unfold levelWeightReal uniformAverage
  rw [show u + 1 / 2 - 2 = u - 3 / 2 by ring]
  ring

theorem levelWeightReal_contDiff : ContDiff ℝ ∞ levelWeightReal :=
  contDiff_const.mul ((uniformAverage_contDiff density_contDiff 2).comp
    (contDiff_id.add contDiff_const))

theorem levelWeight_contDiff : ContDiff ℝ ∞ levelWeight :=
  Complex.ofRealCLM.contDiff.comp levelWeightReal_contDiff

theorem levelWeightReal_bounds (u : ℝ) : 0 ≤ levelWeightReal u ∧ levelWeightReal u ≤ 1 := by
  constructor
  · exact mul_nonneg (by norm_num) (uniformAverage_nonneg (by norm_num) density_nonneg _)
  · have h := uniformAverage_le_mass (by norm_num : (0 : ℝ) < 2) density_integrable density_nonneg (u + 1 / 2)
    rw [integral_density] at h
    unfold levelWeightReal
    linarith

theorem levelWeightReal_eq_one {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : levelWeightReal u = 1 := by
  rw [levelWeightReal_eq_integral]
  have hs : Function.support density ⊆ Ioc (u - 3 / 2) (u + 1 / 2) := by
    intro t ht
    have hh := density_support ht
    constructor <;> linarith [hh.1, hh.2]
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs, integral_density]

theorem levelWeight_eq_one {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : levelWeight u = 1 := by
  simp only [levelWeight, levelWeightReal_eq_one hu hu', Complex.ofReal_one]

theorem levelWeightReal_support : Function.support levelWeightReal ⊆ Icc (-(1 : ℝ)) 2 := by
  intro u hu
  have h : uniformAverage 2 density (u + 1 / 2) ≠ 0 := by
    intro hz
    exact hu (by simp only [levelWeightReal, hz, mul_zero])
  obtain ⟨hl, hh⟩ := uniformAverage_support (by norm_num : (0 : ℝ) < 2) density_support h
  constructor <;> linarith

theorem levelWeight_support : Function.support levelWeight ⊆ Icc (-(1 : ℝ)) 2 := by
  intro u hu
  exact levelWeightReal_support (fun hz => hu (by simp only [levelWeight, hz, Complex.ofReal_zero]))

theorem levelWeightReal_hasCompactSupport : HasCompactSupport levelWeightReal :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc levelWeightReal_support

theorem levelWeight_hasCompactSupport : HasCompactSupport levelWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc levelWeight_support

theorem integral_levelWeightReal : (∫ u : ℝ, levelWeightReal u) = 2 := by
  unfold levelWeightReal
  rw [integral_const_mul, integral_add_right_eq_self,
    integral_uniformAverage (by norm_num : (0 : ℝ) < 2) density_integrable, integral_density, mul_one]

theorem levelWeightReal_deriv (u : ℝ) :
    deriv levelWeightReal u = density (u + 1 / 2) - density (u - 3 / 2) := by
  have hd := ((uniformAverage_contDiff density_contDiff 2).differentiable (by simp) (u + 1 / 2)).hasDerivAt
  have hc := (hd.comp u ((hasDerivAt_id u).add_const (1 / 2))).const_mul 2
  have he : deriv levelWeightReal u = 2 * (deriv (uniformAverage 2 density) (u + 1 / 2) * 1) := by
    change deriv (fun y => 2 * uniformAverage 2 density (y + 1 / 2)) u = _
    simpa only [Function.comp_apply, id_eq] using hc.deriv
  rw [he]
  rw [uniformAverage_deriv density_contDiff.continuous]
  simp only [mul_one]
  rw [show u + 1 / 2 - 2 = u - 3 / 2 by ring]
  ring

theorem levelWeightReal_iteratedDeriv_succ (j : ℕ) (u : ℝ) :
    iteratedDeriv (j + 1) levelWeightReal u =
      iteratedDeriv j density (u + 1 / 2) - iteratedDeriv j density (u - 3 / 2) := by
  rw [iteratedDeriv_succ', show deriv levelWeightReal =
    (fun u => density (u + 1 / 2) - density (u - 3 / 2)) from funext levelWeightReal_deriv]
  have ha : ContDiffAt ℝ j (fun u : ℝ => density (u + 1 / 2)) u :=
    ((density_contDiff.comp (contDiff_id.add contDiff_const)).of_le (by simp)).contDiffAt
  have hb : ContDiffAt ℝ j (fun u : ℝ => density (u - 3 / 2)) u :=
    ((density_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sub ha hb, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]

theorem levelWeightReal_deriv_integrable (j : ℕ) : Integrable (iteratedDeriv j levelWeightReal) :=
  (ContDiff.continuous_iteratedDeriv j levelWeightReal_contDiff (by simp)).integrable_of_hasCompactSupport
    (iteratedDeriv_hasCompactSupport levelWeightReal_hasCompactSupport j)

theorem levelWeightReal_deriv_l1_bound (j : ℕ) (hj : j ≤ 12) :
    (∫ u : ℝ, |iteratedDeriv j levelWeightReal u|) ≤ 2 * (100 : ℝ) ^ j := by
  cases j with
  | zero =>
    simp_rw [iteratedDeriv_zero, abs_of_nonneg (levelWeightReal_bounds _).1]
    rw [integral_levelWeightReal]
    norm_num
  | succ j =>
    have hi : Integrable (fun u => |iteratedDeriv j density u|) := by
      simpa only [Real.norm_eq_abs] using (density_deriv_integrable j).norm
    have ha := hi.comp_add_right (1 / 2 : ℝ)
    have hb := hi.comp_sub_right (3 / 2 : ℝ)
    have hd : Integrable (fun u => |iteratedDeriv (j + 1) levelWeightReal u|) := by
      simpa only [Real.norm_eq_abs] using (levelWeightReal_deriv_integrable (j + 1)).norm
    calc
      _ ≤ ∫ u : ℝ, |iteratedDeriv j density (u + 1 / 2)| + |iteratedDeriv j density (u - 3 / 2)| := by
        apply integral_mono hd (ha.add hb)
        intro u
        change |iteratedDeriv (j + 1) levelWeightReal u| ≤
          |iteratedDeriv j density (u + 1 / 2)| + |iteratedDeriv j density (u - 3 / 2)|
        rw [levelWeightReal_iteratedDeriv_succ]
        exact abs_sub _ _
      _ = (∫ u, |iteratedDeriv j density u|) + ∫ u, |iteratedDeriv j density u| := by
        rw [integral_add ha hb,
          integral_add_right_eq_self (fun u => |iteratedDeriv j density u|),
          integral_sub_right_eq_self (fun u => |iteratedDeriv j density u|)]
      _ ≤ (100 : ℝ) ^ j + (100 : ℝ) ^ j :=
        add_le_add (integral_abs_density_deriv j (by omega)) (integral_abs_density_deriv j (by omega))
      _ ≤ 2 * (100 : ℝ) ^ (j + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) j]

theorem levelWeight_deriv_l1_bound (j : ℕ) (hj : j ≤ 12) :
    (∫ u : ℝ, ‖iteratedDeriv j levelWeight u‖) ≤ 2 * (100 : ℝ) ^ j := by
  have he := iteratedDeriv_ofReal_smooth levelWeightReal_contDiff j
  change iteratedDeriv j levelWeight = _ at he
  rw [he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using levelWeightReal_deriv_l1_bound j hj

end
end Erdos287.ClassicalDI.Tests
