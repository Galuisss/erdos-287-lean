import Erdos287.BesselTransform.MellinTwist
import Erdos287.BesselOrder.TestSupport

/-! The actual probability test used in the first modulus exchange. -/

namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set BesselOrder
open scoped ContDiff Topology

lemma iteratedDeriv_ofReal_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t => (f t : ℂ)) = fun t => ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

def sourceLogTest (Y : ℝ) (hY : 1 ≤ Y) : LogTest Y where
  profile u := (logDensity (u + Real.log (1000 * Y)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (logDensity_contDiff.comp (contDiff_id.add contDiff_const))
  compact := by
    apply HasCompactSupport.intro (K := Icc (-Real.log (1000 * Y)) (1 - Real.log (1000 * Y))) isCompact_Icc
    intro u hu
    have hz : logDensity (u + Real.log (1000 * Y)) = 0 := by
      by_contra hn
      have hs := support_logDensity hn
      exact hu ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hz, Complex.ofReal_zero]
  window u hu := by
    have hr : logDensity (u + Real.log (1000 * Y)) ≠ 0 := by
      intro hz
      exact hu (by simp only [hz, Complex.ofReal_zero])
    apply phi_source_support hY
    change phi Y (Real.exp u) ≠ 0
    simpa only [phi, ite_eq_left (Real.exp_pos u), Real.log_exp] using hr

lemma sourceLogTest_physical (Y : ℝ) (hY : 1 ≤ Y) (x : ℝ) :
    (sourceLogTest Y hY).physical x = (phi Y x : ℂ) := by
  by_cases hx : 0 < x <;> simp only [LogTest.physical, sourceLogTest, phi, hx, ↓reduceIte, Complex.ofReal_zero]

lemma sourceLogTest_iteratedDeriv (Y : ℝ) (hY : 1 ≤ Y) (j : ℕ) :
    iteratedDeriv j (sourceLogTest Y hY).profile =
      fun u => ((iteratedDeriv j logDensity (u + Real.log (1000 * Y)) : ℝ) : ℂ) := by
  change iteratedDeriv j (fun u => (logDensity (u + Real.log (1000 * Y)) : ℂ)) = _
  have hf : ContDiff ℝ ∞ (fun u : ℝ => logDensity (u + Real.log (1000 * Y))) :=
    logDensity_contDiff.comp (contDiff_id.add contDiff_const)
  have he := iteratedDeriv_ofReal_smooth hf j
  simpa only [iteratedDeriv_comp_add_const] using he

lemma tsupport_iteratedDeriv_logDensity (j : ℕ) : tsupport (iteratedDeriv j logDensity) ⊆ Icc (0 : ℝ) 1 := by
  induction j with
  | zero => exact closure_minimal (support_logDensity.trans Ioc_subset_Icc_self) isClosed_Icc
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma integral_abs_iteratedDeriv_logDensity {j : ℕ} (hj : j ≤ 16) :
    (∫ u : ℝ, |iteratedDeriv j logDensity u|) ≤ (68 : ℝ) ^ (j + 1) := by
  let f := fun u : ℝ => |iteratedDeriv j logDensity u|
  have hc : Continuous f := (ContDiff.continuous_iteratedDeriv j logDensity_contDiff (by simp)).abs
  have hi : IntegrableOn f (Icc (0 : ℝ) 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have he : f = (Icc (0 : ℝ) 1).indicator f := by
    funext u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · simp only [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hz : iteratedDeriv j logDensity u = 0 := by
        by_contra hn
        exact hu (tsupport_iteratedDeriv_logDensity j (subset_tsupport _ hn))
      simp only [f, hz, abs_zero]
  calc
    _ = ∫ u in Icc (0 : ℝ) 1, f u := by
      change (∫ u, f u) = _
      conv_lhs => rw [he]
      rw [integral_indicator measurableSet_Icc]
    _ ≤ ∫ u in Icc (0 : ℝ) 1, (68 : ℝ) ^ (j + 1) :=
      setIntegral_mono_on hi (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun u _ => logDensity_derivative_bound j hj u)
    _ = _ := by simp

theorem sourceLogTest_derivativeBudget (Y : ℝ) (hY : 1 ≤ Y) :
    derivativeBudget (sourceLogTest Y hY) ≤ 10000000000000 := by
  have hi (j : ℕ) (hj : j ∈ Finset.range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (sourceLogTest Y hY).profile u‖) ≤ (68 : ℝ) ^ (j + 1) := by
    rw [sourceLogTest_iteratedDeriv]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [integral_add_right_eq_self (fun u : ℝ => |iteratedDeriv j logDensity u|)]
    exact integral_abs_iteratedDeriv_logDensity (by simp only [Finset.mem_range] at hj; omega)
  unfold derivativeBudget
  apply (Finset.sum_le_sum hi).trans
  norm_num [Finset.sum_range_succ]

theorem sourceLogTest_twist_budget (Y : ℝ) (hY : 1 ≤ Y) (t : ℝ) :
    derivativeBudget ((sourceLogTest Y hY).mellinTwist t) ≤ 10000000000000000 * (1 + |t|) ^ 6 := by
  have h := derivativeBudget_mellinTwist (sourceLogTest Y hY) t
  have hp : 0 ≤ (1 + |t|) ^ 6 := by positivity
  have hm := mul_le_mul_of_nonneg_left (sourceLogTest_derivativeBudget Y hY)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 448) hp)
  apply h.trans
  nlinarith

end
end Erdos287.BesselTransform
