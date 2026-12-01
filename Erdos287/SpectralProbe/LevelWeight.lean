import Erdos287.BesselTransform.ConcreteTest

/-! One actual smooth logarithmic level weight, equal to one on every source dyadic block. -/

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set BesselOrder BesselTransform
open scoped Topology ContDiff

def levelLogWeightReal (u : ℝ) : ℝ := spectralCutoff (u - 1) - spectralCutoff (u + 1)
def levelLogWeight (u : ℝ) : ℂ := levelLogWeightReal u

theorem levelLogWeightReal_contDiff : ContDiff ℝ ∞ levelLogWeightReal :=
  (spectralCutoff_contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (spectralCutoff_contDiff.comp (contDiff_id.add contDiff_const))

theorem levelLogWeight_contDiff : ContDiff ℝ ∞ levelLogWeight :=
  Complex.ofRealCLM.contDiff.comp levelLogWeightReal_contDiff

theorem levelLogWeightReal_bounds (u : ℝ) : 0 ≤ levelLogWeightReal u ∧ levelLogWeightReal u ≤ 1 := by
  have ha := KernelIntegrals.averagedCutoff_bounds 16 (u - 1)
  have hb := KernelIntegrals.averagedCutoff_bounds 16 (u + 1)
  have hc := KernelIntegrals.averagedCutoff_antitone 16 (show u - 1 ≤ u + 1 by linarith)
  change 0 ≤ spectralCutoff (u - 1) - spectralCutoff (u + 1) ∧ spectralCutoff (u - 1) - spectralCutoff (u + 1) ≤ 1
  change spectralCutoff (u + 1) ≤ spectralCutoff (u - 1) at hc
  change 0 ≤ spectralCutoff (u - 1) ∧ spectralCutoff (u - 1) ≤ 1 at ha
  change 0 ≤ spectralCutoff (u + 1) ∧ spectralCutoff (u + 1) ≤ 1 at hb
  constructor <;> linarith

theorem levelLogWeight_eq_one {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) : levelLogWeight u = 1 := by
  have ha : spectralCutoff (u - 1) = 1 := KernelIntegrals.averagedCutoff_eq_one (by linarith)
  have hb : spectralCutoff (u + 1) = 0 := KernelIntegrals.averagedCutoff_eq_zero (by linarith)
  simp only [levelLogWeight, levelLogWeightReal, ha, hb, sub_zero, Complex.ofReal_one]

theorem levelLogWeightReal_support : Function.support levelLogWeightReal ⊆ Icc (-1 : ℝ) 2 := by
  intro u hu
  constructor
  · by_contra hh
    have ha : spectralCutoff (u - 1) = 1 := KernelIntegrals.averagedCutoff_eq_one (by linarith)
    have hb : spectralCutoff (u + 1) = 1 := KernelIntegrals.averagedCutoff_eq_one (by linarith)
    exact hu (by simp only [levelLogWeightReal, ha, hb, sub_self])
  · by_contra hh
    have ha : spectralCutoff (u - 1) = 0 := KernelIntegrals.averagedCutoff_eq_zero (by linarith)
    have hb : spectralCutoff (u + 1) = 0 := KernelIntegrals.averagedCutoff_eq_zero (by linarith)
    exact hu (by simp only [levelLogWeightReal, ha, hb, sub_self])

theorem levelLogWeight_support : Function.support levelLogWeight ⊆ Icc (-1 : ℝ) 2 := by
  intro u hu
  exact levelLogWeightReal_support (fun hz => hu (by simp only [levelLogWeight, hz, Complex.ofReal_zero]))

theorem levelLogWeight_hasCompactSupport : HasCompactSupport levelLogWeight :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc levelLogWeight_support

lemma levelLogWeightReal_iteratedDeriv (j : ℕ) (u : ℝ) :
    iteratedDeriv j levelLogWeightReal u =
      iteratedDeriv j spectralCutoff (u - 1) - iteratedDeriv j spectralCutoff (u + 1) := by
  unfold levelLogWeightReal
  have hf : ContDiff ℝ j (fun u : ℝ => spectralCutoff (u - 1)) :=
    (spectralCutoff_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
  have hg : ContDiff ℝ j (fun u : ℝ => spectralCutoff (u + 1)) :=
    (spectralCutoff_contDiff.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,
    iteratedDeriv_comp_sub_const, iteratedDeriv_comp_add_const]

theorem levelLogWeightReal_iteratedDeriv_bound {j : ℕ} (hj : j ≤ 17) (u : ℝ) :
    |iteratedDeriv j levelLogWeightReal u| ≤ 2 * (68 : ℝ) ^ j := by
  have ha : |iteratedDeriv j spectralCutoff (u - 1)| ≤ (68 : ℝ) ^ j := by
    simpa only [spectralCutoff, Nat.cast_ofNat, show (4 : ℝ) * 16 + 4 = 68 by norm_num] using
      KernelIntegrals.averagedCutoff_derivative_bound 16 j (by omega) (u - 1)
  have hb : |iteratedDeriv j spectralCutoff (u + 1)| ≤ (68 : ℝ) ^ j := by
    simpa only [spectralCutoff, Nat.cast_ofNat, show (4 : ℝ) * 16 + 4 = 68 by norm_num] using
      KernelIntegrals.averagedCutoff_derivative_bound 16 j (by omega) (u + 1)
  rw [levelLogWeightReal_iteratedDeriv]
  exact (abs_sub _ _).trans (by linarith)

lemma levelLogWeightReal_tsupport_iteratedDeriv (j : ℕ) :
    tsupport (iteratedDeriv j levelLogWeightReal) ⊆ Icc (-1 : ℝ) 2 := by
  induction j with
  | zero => exact closure_minimal levelLogWeightReal_support isClosed_Icc
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

theorem levelLogWeightReal_iteratedDeriv_integral {j : ℕ} (hj : j ≤ 17) :
    (∫ u : ℝ, |iteratedDeriv j levelLogWeightReal u|) ≤ 6 * (68 : ℝ) ^ j := by
  let f := fun u : ℝ => |iteratedDeriv j levelLogWeightReal u|
  have hc : Continuous f := (ContDiff.continuous_iteratedDeriv j levelLogWeightReal_contDiff (by simp)).abs
  have hi : IntegrableOn f (Icc (-1 : ℝ) 2) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have he : f = (Icc (-1 : ℝ) 2).indicator f := by
    funext u
    by_cases hu : u ∈ Icc (-1 : ℝ) 2
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hz : iteratedDeriv j levelLogWeightReal u = 0 := by
        by_contra hn
        exact hu (levelLogWeightReal_tsupport_iteratedDeriv j (subset_tsupport _ hn))
      simpa only [f, abs_zero] using congrArg abs hz
  calc
    _ = ∫ u in Icc (-1 : ℝ) 2, f u := by
      change (∫ u, f u) = _
      conv_lhs => rw [he]
      rw [integral_indicator measurableSet_Icc]
    _ ≤ ∫ u in Icc (-1 : ℝ) 2, (2 * (68 : ℝ) ^ j) :=
      setIntegral_mono_on hi (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc (fun u _ => levelLogWeightReal_iteratedDeriv_bound hj u)
    _ = _ := by simp; norm_num; ring

theorem levelLogWeight_iteratedDeriv_integral {j : ℕ} (hj : j ≤ 17) :
    (∫ u : ℝ, ‖iteratedDeriv j levelLogWeight u‖) ≤ 6 * (68 : ℝ) ^ j := by
  have he := iteratedDeriv_ofReal_smooth levelLogWeightReal_contDiff j
  change iteratedDeriv j levelLogWeight = _ at he
  rw [he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using levelLogWeightReal_iteratedDeriv_integral hj

end
end Erdos287.SpectralProbe
