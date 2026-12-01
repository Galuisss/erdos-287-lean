import Erdos287.ClassicalDI.Tests.LogTest

/-! Explicit L¹ derivative budgets of the uniform convolution test. -/

namespace Erdos287.ClassicalDI.Tests

noncomputable section

open MeasureTheory Set KernelIntegrals BesselTransform
open scoped ContDiff Convolution

set_option backward.isDefEq.respectTransparency false

theorem uniformDensity_hasCompactSupport {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (uniformDensity a) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (0 : ℝ) a) isCompact_Icc
  intro t ht
  by_contra h
  have hz : uniformDensity a t = 0 := by
    apply Set.indicator_of_notMem
    intro hs
    exact h ⟨hs.1.le, hs.2⟩
  exact ht hz

theorem uniformAverage_hasCompactSupport {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (uniformAverage a f) := by
  rw [uniformAverage_eq_convolution ha]
  exact (uniformDensity_hasCompactSupport ha).convolution (ContinuousLinearMap.mul ℝ ℝ) hf

theorem averageIterate_hasCompactSupport {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : HasCompactSupport f) (n : ℕ) : HasCompactSupport (averageIterate a f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact uniformAverage_hasCompactSupport ha ih

theorem iteratedDeriv_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem averageIterate_deriv_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n j : ℕ) :
    Integrable (iteratedDeriv j (averageIterate a f n)) :=
  (ContDiff.continuous_iteratedDeriv j (averageIterate_contDiff hf a n) (by simp)).integrable_of_hasCompactSupport
    (iteratedDeriv_hasCompactSupport (averageIterate_hasCompactSupport ha hc n) j)

theorem averageIterate_integral_abs_deriv_le {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hm : (∫ x, f x) = 1) (n j : ℕ) (hj : j ≤ n) :
    (∫ x, |iteratedDeriv j (averageIterate a f n) x|) ≤ (2 / a) ^ j := by
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp only [averageIterate, iteratedDeriv_zero, abs_of_nonneg (hn _), pow_zero, hm, le_refl]
  | succ n ih =>
    cases j with
    | zero =>
      simp_rw [iteratedDeriv_zero, abs_of_nonneg (averageIterate_nonneg ha hn (n + 1) _)]
      rw [integral_averageIterate ha hi, hm, pow_zero]
    | succ j =>
      let F : ℝ → ℝ := iteratedDeriv j (averageIterate a f n)
      have hFi : Integrable F := averageIterate_deriv_integrable ha hf hc n j
      have hFa : Integrable (fun x => |F x|) := by simpa only [Real.norm_eq_abs] using hFi.norm
      have hFs : Integrable (fun x => |F (x - a)|) := hFa.comp_sub_right a
      have hD : Integrable (fun x => |iteratedDeriv (j + 1) (averageIterate a f (n + 1)) x|) := by
        simpa only [Real.norm_eq_abs] using (averageIterate_deriv_integrable ha hf hc (n + 1) (j + 1)).norm
      calc
        _ ≤ ∫ x, (|F x| + |F (x - a)|) / a := by
          apply integral_mono hD ((hFa.add hFs).div_const a)
          intro x
          change |iteratedDeriv (j + 1) (averageIterate a f (n + 1)) x| ≤ (|F x| + |F (x - a)|) / a
          rw [averageIterate_iteratedDeriv_succ hf, abs_div, abs_of_pos ha]
          exact div_le_div_of_nonneg_right (abs_sub _ _) ha.le
        _ = ((∫ x, |F x|) + ∫ x, |F x|) / a := by
          rw [integral_div, integral_add hFa hFs,
            integral_sub_right_eq_self (fun x => |F x|)]
        _ ≤ ((2 / a) ^ j + (2 / a) ^ j) / a :=
          div_le_div_of_nonneg_right (add_le_add (ih j (by omega)) (ih j (by omega))) ha.le
        _ = (2 / a) ^ (j + 1) := by rw [pow_succ]; ring

theorem density_deriv_integrable (j : ℕ) : Integrable (iteratedDeriv j density) :=
  (ContDiff.continuous_iteratedDeriv j density_contDiff (by simp)).integrable_of_hasCompactSupport
    (iteratedDeriv_hasCompactSupport density_hasCompactSupport j)

theorem integral_abs_density_deriv (j : ℕ) (hj : j ≤ 12) :
    (∫ x, |iteratedDeriv j density x|) ≤ (100 : ℝ) ^ j := by
  change (∫ x, |iteratedDeriv j (fun x => averageIterate uniformWidth seed 16 (x + 4 / 25)) x|) ≤ _
  rw [iteratedDeriv_comp_add_const,
    integral_add_right_eq_self (fun x => |iteratedDeriv j (averageIterate uniformWidth seed 16) x|)]
  simpa only [uniformWidth, show (2 : ℝ) / (1 / 50) = 100 by norm_num] using
    averageIterate_integral_abs_deriv_le uniformWidth_pos seed_contDiff seed_hasCompactSupport
      seed_nonneg integral_seed 16 j (by omega)

theorem logTest_iteratedDeriv (Y : ℝ) (hY : 1 ≤ Y) (j : ℕ) :
    iteratedDeriv j (logTest Y hY).profile =
      fun u => ((iteratedDeriv j density (u + Real.log (1000 * Y)) : ℝ) : ℂ) := by
  change iteratedDeriv j (fun u => (density (u + Real.log (1000 * Y)) : ℂ)) = _
  have hf : ContDiff ℝ ∞ (fun u : ℝ => density (u + Real.log (1000 * Y))) :=
    density_contDiff.comp (contDiff_id.add contDiff_const)
  simpa only [iteratedDeriv_comp_add_const] using iteratedDeriv_ofReal_smooth hf j

theorem logTest_derivativeBudget (Y : ℝ) (hY : 1 ≤ Y) :
    derivativeBudget (logTest Y hY) ≤ 10000000000000 := by
  have hi (j : ℕ) (hj : j ∈ Finset.range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (logTest Y hY).profile u‖) ≤ (100 : ℝ) ^ j := by
    rw [logTest_iteratedDeriv]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [integral_add_right_eq_self (fun u => |iteratedDeriv j density u|)]
    exact integral_abs_density_deriv j (by have := Finset.mem_range.mp hj; omega)
  unfold derivativeBudget
  apply (Finset.sum_le_sum hi).trans
  norm_num [Finset.sum_range_succ]

theorem logTest_twist_budget (Y : ℝ) (hY : 1 ≤ Y) (t : ℝ) :
    derivativeBudget ((logTest Y hY).mellinTwist t) ≤ 10000000000000000 * (1 + |t|) ^ 6 := by
  have h := derivativeBudget_mellinTwist (logTest Y hY) t
  have hm := mul_le_mul_of_nonneg_left (logTest_derivativeBudget Y hY)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 448) (by positivity : 0 ≤ (1 + |t|) ^ 6))
  have hp : 0 ≤ (1 + |t|) ^ 6 := by positivity
  apply h.trans
  nlinarith

end
end Erdos287.ClassicalDI.Tests
